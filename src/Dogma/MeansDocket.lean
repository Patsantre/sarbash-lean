import Dogma.MeansDebit
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset




abbrev Papers := Key → Option (Item Statement)

def actual (p : Rule) (d : Facts) (w : World) (x : Item Statement) :=
  let f := probe d x.time x.what.amount w
  let g := {f with d:={f.d with notice:=x}}
  Veto.qualify p.guard d.ban g (w.law,w.terms)

def registry (p : Rule) (d : Facts) (w : World) (papers : Papers) : Register.Registry :=
  {rights:=fun j => if j=d.principal.b.key then some d.principal
      else if j=d.opposite.b.key then some d.opposite else none,
   born:=fun j => if j=d.principal.b.key then some d.birth
      else if j=d.opposite.b.key then some d.otherBirth else none,
   acts:=fun j => (papers j).map (actual p d w),
   copies:=fun j => (papers j).map (fun x => ⟨j,x.what⟩)}

def policy (p : Rule) : Register.Policy := ⟨p.hearing,.capped⟩

structure Docket where
  facts : Facts
  relation : Relation
  history : History
  papers : Papers := fun _ => none
  entries : List Register.Event := []
  bank : Bank

def journal (p : Rule) (a : Docket) (t : Moment) (w : World) :=
  Register.report (registry p a.facts w a.papers) (policy p) a.entries t

theorem journal_iff (p : Rule) (a : Docket) (t : Moment) (w : World) (s : Register.Ledger) :
    journal p a t w=some s ↔
      Trace.Admissible (Register.through a.entries t) ∧
      Register.Sequence (registry p a.facts w a.papers) (policy p) {} (Register.through a.entries t) s :=
  Register.report_iff ..

theorem conservation (p : Rule) (a : Docket) (t : Moment) (w : World) (s : Register.Ledger)
    (ok : journal p a t w=some s) (sep : a.facts.opposite.b.key ≠ a.facts.principal.b.key) :
    Register.room s a.facts.principal + Register.used s a.facts.principal.b.key =
      a.facts.principal.b.units ∧
    Register.room s a.facts.opposite + Register.used s a.facts.opposite.b.key =
      a.facts.opposite.b.units := by
  unfold journal at ok
  have f := Register.ceiling ok (i:=a.facts.principal.b.key)
    (c:=a.facts.principal) (by simp [registry])
  have g := Register.ceiling ok (i:=a.facts.opposite.b.key)
    (c:=a.facts.opposite) (by simp [registry,sep])
  simp only [Register.room,Register.used];omega

def fresh (h : History) (k : Key) :=
  h.request.uid != k && h.answer.all (fun q => q.uid != k)

def actFresh (h : History) (xs : List Register.Event) (e : Register.Event) :=
  match e.what with
  | .payment _ => true
  | .delivery id _ => fresh h id && xs.all (fun r => id != r.uid)

def distinct (h : History) (xs : List Register.Event) (e : Register.Event) :=
  fresh h e.uid && actFresh h xs e && h.request.time.earlier e.time &&
  h.answer.all fun q => q.time != e.time && q.what.received != some e.time

def dated (d : Facts) :=
  match d.opposite.term with
  | .on u => d.otherBirth.through u
  | _ => true

theorem dated_iff (d : Facts) : dated d=true ↔
    ∀ u, d.opposite.term=.on u → d.otherBirth.through u=true := by
  cases e : d.opposite.term <;> simp [dated,e]




def hear (a : Docket) (t : Moment) : Option Nat := do
  let d := a.facts
  let h := visibleHistory a.history t
  let due ← match d.principal.term with | .on u => some u | _ => none
  if d.principal.b=a.relation.debt ∧ d.opposite.b.key ≠ d.principal.b.key ∧
    d.birth.through due=true ∧ a.relation.opened.through h.request.time=true ∧
    d.principal.b.conduct=.doAct ∧ dated d=true ∧
    currentBank a.bank t=true ∧ (Register.through a.entries t).all (distinct h (Register.through a.entries t))=true then
    prelim .citation .receipt a.relation due t (some h)
  else none

def HearingAt (a : Docket) (t : Moment) (amount : Nat) :=
  let d := a.facts
  let h := visibleHistory a.history t
  ∃ u, d.principal.term=.on u ∧ d.principal.b=a.relation.debt ∧
    d.opposite.b.key ≠ d.principal.b.key ∧ d.birth.through u=true ∧
    a.relation.opened.through h.request.time=true ∧ d.principal.b.conduct=.doAct ∧
    (∀ v, d.opposite.term=.on v → d.otherBirth.through v=true) ∧ currentBank a.bank t=true ∧
    (∀ e, e ∈ Register.through a.entries t → distinct h (Register.through a.entries t) e=true) ∧
    Established .citation a.relation t ∧ addressed a.relation u t h.request=true ∧
    (∀ e, h.answer=some e → valid h.request e=true) ∧
    schedule .receipt h t=amount

theorem hear_iff (a : Docket) (t : Moment) (amount : Nat) :
    hear a t = some amount ↔ HearingAt a t amount := by
  have cond (b : Prop) [Decidable b] (x : Option Nat) :
      (if b then x else none) = some amount ↔ b ∧ x=some amount := by
    by_cases f : b <;> simp [f]
  cases e : a.facts.principal.term <;>
    simp [hear,HearingAt,e,bind,Option.bind,cond,prelim_iff,dated_iff,List.all_eq_true,and_assoc]
end Dogma.Secondary.Means.Instant
