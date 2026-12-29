import Dogma.SecondDemand
import Dogma.Performance




set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix
open Offset

def prior (a : Docket) := Register.through a.entries a.history.request.time
def rest (a : Docket) := a.entries.filter (fun x => a.history.request.time.earlier x.time)
def cash (es : List Register.Event) : List (Item Delivery) :=
  es.filterMap fun x => match x.what with
    | .payment y => some ⟨x.uid,x.deal,x.time,y⟩
    | .delivery .. => none

def opening (a : Docket) := balance a.relation.debt a.history.request.time (cash (prior a))

def payment (a : Docket) (x : Register.Event) :=
  a.facts.birth.through x.time && x.time.earlier a.history.request.time &&
    match x.what with
    | .payment y => a.relation.debt.direct ⟨x.uid,x.deal,x.time,y⟩
    | .delivery .. => false

theorem entered (a x) : payment a x=true ↔
    a.facts.birth.through x.time=true ∧ x.time.earlier a.history.request.time=true ∧
    ∃ y,x.what=.payment y ∧ Qualifies a.relation.debt ⟨x.uid,x.deal,x.time,y⟩ := by
  cases h : x.what <;> simp [payment,h,direct_iff,and_assoc]

def original (a : Docket) (d : Demand) :=
  match a.facts.principal.term with
  | .on u => a.facts.birth.through u && addressed a.relation u d.time a.history.request
  | _ => false

theorem initial (a d) : original a d=true ↔ ∃ u,a.facts.principal.term=.on u ∧
    a.facts.birth.through u=true ∧ addressed a.relation u d.time a.history.request=true := by
  cases k : a.facts.principal.term <;> simp [original,k]

def ready (a : Docket) (d : Demand) (full : Evidence) :=
  let r := a.history.request
  let h := visibleHistory a.history d.time
  full==.yes && original a d && a.facts.right==.yes && a.relation.debt==a.facts.principal.b &&
    a.relation.debt.conduct==.doAct && a.relation.debt.object==.money d.what.currency &&
    a.relation.debt.debtor != a.relation.debt.creditor && decide (0<a.relation.debt.units) &&
    r.time.earlier d.time && good a d && Trace.ordered (Register.through a.entries d.time) &&
    (prior a).all (fun x => payment a x && fresh h x.uid &&
      !(a.papers x.uid).any (fun y => y.time.through d.time))

def Valid (a : Docket) (d : Demand) (full : Evidence) :=
  let r := a.history.request
  let h := visibleHistory a.history d.time
  full=.yes ∧ original a d=true ∧ a.facts.right=.yes ∧ a.relation.debt=a.facts.principal.b ∧
    a.relation.debt.conduct=.doAct ∧ a.relation.debt.object=.money d.what.currency ∧
    a.relation.debt.debtor≠a.relation.debt.creditor ∧ 0<a.relation.debt.units ∧
    r.time.earlier d.time=true ∧ Linked a d ∧ Trace.Admissible (Register.through a.entries d.time) ∧
    ∀ x∈prior a,payment a x=true ∧ fresh h x.uid=true ∧
      (a.papers x.uid).any (fun y => y.time.through d.time)=false

theorem complete (a d full) : ready a d full=true ↔ Valid a d full := by
  simp [ready,Valid,good_iff,List.all_eq_true,Trace.ordered_iff,and_assoc]

theorem opening_iff (a k) : opening a=k ↔
    ∃ n,Received a.relation.debt a.history.request.time (cash (prior a)) n ∧
      Balances a.relation.debt.units n k := balance_iff ..

theorem partition (a : Docket) (x : Register.Event) :
    (x∈prior a ∨ x∈rest a) ↔ x∈a.entries := by
  simp only [prior,Register.through,rest,List.mem_filter,Moment.before_iff,Moment.through_iff]
  constructor
  · rintro (h|h) <;> exact h.1
  intro m
  by_cases k : a.history.request.time.day<x.time.day ∨
      a.history.request.time.day=x.time.day ∧ a.history.request.time.pos<x.time.pos
  · exact Or.inr ⟨m,k⟩
  exact Or.inl ⟨m,by omega⟩

theorem once (a : Docket) (x : Register.Event) (k : x∈prior a) : x∉rest a := by
  simp only [prior,Register.through,rest,List.mem_filter,Moment.before_iff,Moment.through_iff] at k ⊢
  intro h
  omega

def residual (a : Docket) : Docket :=
  let b := {a.relation.debt with units:=(opening a).openAmount}
  {a with facts:={a.facts with principal:={a.facts.principal with b:=b}},
          relation:={a.relation with debt:=b}, entries:=rest a}

inductive Outcome where
  | spent (extra : Nat)
  | oversized (available : Nat)
  | assessed (result : Evidence)
  deriving Repr, DecidableEq

def reviewAt (v : View) (a : Docket) (d : Demand) (full : Evidence) : Option Outcome :=
  if ready a d full then
    if (opening a).openAmount=0 then some (.spent (opening a).extra)
    else if (opening a).openAmount < a.history.request.what.amount then
      some (.oversized (opening a).openAmount)
    else (examine v (residual a) d).map Outcome.assessed
  else none

theorem spent (v a d full n) :
    reviewAt v a d full=some (.spent n) ↔
      Valid a d full ∧ (opening a).openAmount=0 ∧ (opening a).extra=n := by
  cases k : examine v (residual a) d <;>
    by_cases q : (opening a).openAmount=0 <;>
    by_cases j : (opening a).openAmount<a.history.request.what.amount <;>
    simp [reviewAt,k,←complete,q,j]

theorem oversized (v a d full n) :
    reviewAt v a d full=some (.oversized n) ↔ Valid a d full ∧
      0<(opening a).openAmount ∧ (opening a).openAmount<a.history.request.what.amount ∧
      (opening a).openAmount=n := by
  cases k : examine v (residual a) d <;>
    by_cases q : (opening a).openAmount=0 <;>
    by_cases j : (opening a).openAmount<a.history.request.what.amount <;>
    simp [reviewAt,k,←complete,q,j, Nat.pos_iff_ne_zero]

theorem current (v a d full e) :
    reviewAt v a d full=some (.assessed e) ↔
      Valid a d full ∧ 0<(opening a).openAmount ∧
      a.history.request.what.amount≤(opening a).openAmount ∧ examine v (residual a) d=some e := by
  cases k : examine v (residual a) d <;>
    by_cases q : (opening a).openAmount=0 <;>
    by_cases j : (opening a).openAmount<a.history.request.what.amount <;>
    simp [reviewAt,k,←complete,q,j,Nat.pos_iff_ne_zero,←Nat.not_lt]

end Dogma.Secondary.Means.Instant.Presentation.Prefix
