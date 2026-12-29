import Dogma.ReplySeveral


set_option autoImplicit false
namespace Dogma.Secondary.Correspondence
open Means Means.Instant Means.Instant.Presentation Offset

inductive Start where | primary | additional deriving Repr, DecidableEq
structure Series where
  file : Docket
  more : List Answer
  demand : Presentation.Demand
  complete : Evidence

def letters (a : Series) :=
  seen (a.file.history.answer.toList ++ a.more) a.demand.time

def earlier (x : Start) (a : Series) :=
  x==.additional || a.file.relation.opened.through a.file.history.request.time

def linkedTo (a : Series) (e : Answer) :=
  let c := a.file.history.request
  valid c e && apart a.demand e &&
  !(a.file.papers e.uid).any (fun p => p.time.through a.demand.time) &&
  (Register.through a.file.entries a.demand.time).all (fun y =>
    e.uid != y.uid && e.time != y.time && e.what.received != some y.time &&
    match y.what with | .payment _ => true | .delivery k _ => k != e.uid)

def acceptable (x : Start) (a : Series) :=
  let b := a.file
  let r := Prefix.residual b
  Prefix.ready b a.demand a.complete &&
  decide (b.history.request.what.amount≤(Prefix.opening b).openAmount) &&
  earlier x a && existsAt .citation r.relation a.demand.time &&
  r.facts.principal.b.key != r.facts.opposite.b.key && dated r.facts &&
  currentBank b.bank a.demand.time &&
  (Register.through r.entries a.demand.time).all
    (distinct (visibleHistory b.history a.demand.time) (Register.through r.entries a.demand.time)) &&
  Trace.ordered (letters a) && (letters a).all (linkedTo a)

def Well (x : Start) (a : Series) :=
  let b := a.file
  let r := Prefix.residual b
  Prefix.Valid b a.demand a.complete ∧
  b.history.request.what.amount≤(Prefix.opening b).openAmount ∧
  (x=.additional ∨ b.relation.opened.through b.history.request.time=true) ∧
  Established .citation r.relation a.demand.time ∧
  r.facts.principal.b.key ≠ r.facts.opposite.b.key ∧
  (∀ u,r.facts.opposite.term=.on u → r.facts.otherBirth.through u=true) ∧
  currentBank b.bank a.demand.time=true ∧
  (∀ e∈Register.through r.entries a.demand.time,
    distinct (visibleHistory b.history a.demand.time) (Register.through r.entries a.demand.time) e=true) ∧
  Trace.Admissible (letters a) ∧ ∀ e∈letters a,linkedTo a e=true

theorem fit (x a) : acceptable x a=true ↔ Well x a := by
  simp [acceptable,Well,Prefix.complete,earlier,source_iff,dated_iff,List.all_eq_true,
    Trace.ordered_iff,and_assoc]

def price (w : Clock) (a : Series) := extent w a.file.history.request (letters a) a.demand.time
def preliminary (x : Start) (w : Clock) (a : Series) :=
  if acceptable x a then some (price w a) else none

theorem entitled (x w a n) (pos : 0<n) :
    (∃ m,preliminary x w a=some m ∧ n≤m) ↔ Well x a ∧ n≤a.file.history.request.what.amount ∧
      (Overdue w a.file.history.request (letters a) a.demand.time ∨
        ∃ e∈letters a, ∃ u,e.what.received=some u ∧ u.earlier a.demand.time=true ∧ n≤e.what.refused) := by
  have l (u : Well x a) : price w a ≤ a.file.history.request.what.amount := by
    apply limit
    intro e m
    have k := u.2.2.2.2.2.2.2.2.2 e m
    simp only [linkedTo,Bool.and_eq_true] at k
    exact k.1.1.1
  cases h : acceptable x a with
  | false => simp [preliminary,h,←fit]
  | true =>
    have good := (fit ..).mp h
    simp only [preliminary,h,if_true,Option.some.injEq,exists_eq_left',good,true_and]
    constructor
    · intro k
      have m := Nat.le_trans k (l good)
      exact ⟨m,(threshold _ _ _ _ _ pos m).mp k⟩
    · rintro ⟨m,p⟩
      exact (threshold _ _ _ _ _ pos m).mpr p

theorem ceiling (x a w) (ok : Well x a) :
    price w a ≤ (Prefix.residual a.file).facts.principal.b.units ∧
    (Prefix.residual a.file).facts.opposite.b.key ≠ (Prefix.residual a.file).facts.principal.b.key := by
  refine ⟨Nat.le_trans (limit _ _ _ _ ?_) ok.2.1, Ne.symm ok.2.2.2.2.1⟩
  intro e m
  have k := ok.2.2.2.2.2.2.2.2.2 e m
  simp only [linkedTo,Bool.and_eq_true] at k
  exact k.1.1.1

theorem original (x w a) (ok : Well x a) (one : a.more=[]) :
    preliminary x w a=some (schedule w (visibleHistory a.file.history a.demand.time) a.demand.time) := by
  simp [preliminary,(fit ..).mpr ok,price,letters,one,singleton]

def rows (v : View) (w : Clock) (a : Series) :=
  let r := Prefix.residual a.file
  (choices r).map fun c => (c,opinion v r a.demand.time (price w a) c)
def evaluate (x : Start) (v : View) (w : Clock) (a : Series) :=
  if acceptable x a then some (rows v w a) else none

theorem exact (x v w a rs) :
    evaluate x v w a=some rs ↔ Well x a ∧ rows v w a=rs := by
  cases h : acceptable x a <;> simp [evaluate,h,←fit]

theorem available (v w a c o) : (c,o)∈rows v w a ↔
    Known (Prefix.residual a.file) c ∧
    opinion v (Prefix.residual a.file) a.demand.time (price w a) c=o := by
  simp [rows,List.mem_map,choices_iff]
  constructor
  · rintro ⟨k,h,rfl,p⟩;exact ⟨h,p⟩
  · rintro ⟨h,p⟩;exact ⟨_,h,rfl,p⟩

theorem legacyRows (v a) (one : a.more=[]) (ok : Well .primary a) (rs)
    (s : consult v (Prefix.residual a.file) a.demand.time=some rs) :
    evaluate .primary v .receipt a=some rs := by
  obtain ⟨n,h,rfl⟩ := (consult_iff ..).mp s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := h
  have p : price .receipt a=n := by
    rw [price,letters,one,List.append_nil,singleton]; exact eq
  exact (exact ..).mpr ⟨ok,by simp only [rows,p]⟩
end Dogma.Secondary.Correspondence
