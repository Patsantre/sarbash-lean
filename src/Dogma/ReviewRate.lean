import Dogma.SecondLayer


set_option autoImplicit false
namespace Dogma.Overdue.Review
open Injury.Selection (Event)
inductive Reading where | quotation | analogy deriving DecidableEq, Repr
inductive Floor where | simple | keepMethod | unresolved deriving DecidableEq, Repr
structure Calculation where
  byAgreement : Bool
  agreedTotal : Nat
  ordinary : Nat
  adjusted : Nat
  untouched : Nat
  deriving DecidableEq, Repr
def minimum (f : Floor) (a : Calculation) :=
  let x := max a.untouched a.ordinary
  let y := max a.untouched a.adjusted
  match f with
  | .simple => some x
  | .keepMethod => some y
  | .unresolved => if x=y then some x else none
theorem conflict (a) : minimum .unresolved a=none ↔
    max a.untouched a.ordinary≠max a.untouched a.adjusted := by
  simp [minimum]

structure Application where
  event : Event
  untilDate : Moment
  applicant : Person
  filed : Moment
  deriving DecidableEq, Repr
structure Bill where
  event : Event
  untilDate : Moment
  bill : Calculation
  deriving DecidableEq, Repr
structure Review where
  event : Event
  untilDate : Moment
  known : Moment
  motion : Option Application
  manifest : Bool
  proposed : Nat
  deriving DecidableEq, Repr

def applies (j : Review) (m : Application) :=
  m.event==j.event && m.untilDate==j.untilDate && m.applicant==j.event.obligation.debtor &&
    m.filed.inside j.event.stamp j.known
def grounds (v : Reading) (a : Calculation) (j : Review) :=
  (a.byAgreement || v==.analogy) && j.manifest && j.motion.any (applies j)
def May (v : Reading) (a : Calculation) (j : Review) :=
  (a.byAgreement=true ∨ v=.analogy) ∧ j.manifest=true ∧
  ∃ m, j.motion=some m ∧ m.event=j.event ∧ m.untilDate=j.untilDate ∧
    m.applicant=j.event.obligation.debtor ∧ j.event.stamp.through m.filed=true ∧
    m.filed.through j.known=true
theorem requirements (v a j) : grounds v a j=true ↔ May v a j := by
  simp [grounds,applies,Moment.inside,May,Bool.and_eq_true,and_assoc,Option.any]
  cases j.motion <;> simp [and_assoc]

inductive Ruling where
  | award (amount : Nat)
  | below (floor : Nat)
  | belowBoth (low high : Nat)
  | invalid
  | pending
  deriving DecidableEq, Repr
def usual (a : Calculation) := max a.untouched a.ordinary
def alternate (a : Calculation) := max a.untouched a.adjusted
def high (f : Floor) (a : Calculation) :=
  match f with
  | .simple => usual a
  | .keepMethod => alternate a
  | .unresolved => max (usual a) (alternate a)

def assessLower (f : Floor) (a : Calculation) (x : Nat) :=
  if high f a ≤ x then Ruling.award x
  else match minimum f a with
  | some n => .below n
  | none =>
    let lo := min (usual a) (alternate a)
    if x<lo then .belowBoth lo (high f a) else .pending

theorem assessed (f a y x) :
    assessLower f a y=.award x ↔ x=y ∧ high f a≤x := by
  by_cases h : high f a ≤ y
  · simp [assessLower,h]; omega
  simp only [assessLower,if_neg h]
  cases minimum f a
  · simp; split <;> simp <;> omega
  · simp; omega

def decideAmount (v : Reading) (a : Calculation) (f : Floor) (j : Review) :=
  if j.proposed=a.agreedTotal then Ruling.award a.agreedTotal
  else if j.proposed>a.agreedTotal || !grounds v a j then .invalid
  else assessLower f a j.proposed

theorem award (v a f j x) : decideAmount v a f j=.award x ↔
    (j.proposed=a.agreedTotal ∧ x=a.agreedTotal) ∨
    (j.proposed<a.agreedTotal ∧ May v a j ∧ x=j.proposed ∧ high f a≤x) := by
  simp only [← requirements]
  by_cases e : j.proposed=a.agreedTotal
  · simp [decideAmount,e,eq_comm (a:=a.agreedTotal)]
  by_cases q : j.proposed>a.agreedTotal
  · simp [decideAmount,e,q,Nat.not_lt_of_ge (Nat.le_of_lt q)]
  have lt : j.proposed<a.agreedTotal := by omega
  cases g : grounds v a j <;> simp [decideAmount,e,q,lt,g,assessed]

def debt (e : Event) :=
  let b := e.obligation
  Foreign.money b.object && b.conduct==.doAct && 0<b.units && b.debtor != b.creditor &&
    e.suitable

theorem moneyDue (e) :
    debt e=true ↔ (∃ k, e.obligation.object=.money k) ∧ e.obligation.conduct=.doAct ∧
      0<e.obligation.units ∧ e.obligation.debtor≠e.obligation.creditor ∧
      (e.kind=.missing ∨ e.kind=.defective) := by
  simp [debt,Foreign.money_iff,and_assoc,Event.suitable]
  cases e.obligation.conduct <;> simp

def valid (a : Bill) (s : Moment) (j : Review) :=
  debt a.event && decide (a.bill.untouched≤a.bill.agreedTotal) &&
  a.event==j.event && a.untilDate==j.untilDate && a.event.stamp.through a.untilDate &&
  a.untilDate.through j.known && a.untilDate.through s
def evaluate (v : Reading) (a : Bill) (s : Moment) (f : Floor) (j : Review) :=
  if !valid a s j then Ruling.invalid
  else if !j.known.through s then .award a.bill.agreedTotal
  else decideAmount v a.bill f j

theorem lower (v a s f j x) (p : x<a.bill.agreedTotal) :
    evaluate v a s f j=.award x ↔ valid a s j=true ∧ j.known.through s=true ∧
      May v a.bill j ∧ x=j.proposed ∧ high f a.bill≤x := by
  cases h : valid a s j <;> cases k : j.known.through s <;>
    simp [evaluate,h,k,award,Ne.symm (Nat.ne_of_lt p),Nat.ne_of_lt p]
  intro _ e _; omega

theorem retained (v a s f j) (h : valid a s j=true) (e : j.proposed=a.bill.agreedTotal) :
    evaluate v a s f j=.award a.bill.agreedTotal := by
  cases k : j.known.through s <;> simp [evaluate,h,k,decideAmount,e]

end Dogma.Overdue.Review
