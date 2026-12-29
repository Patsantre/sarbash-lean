import Dogma.Nature
import Obligations.PerformanceInKind
set_option autoImplicit false
namespace Dogma.Redress.Nature
inductive Route where | creditor (who : Person) | treasury deriving DecidableEq, Repr
inductive Criterion where | principles | exceeds deriving DecidableEq, Repr
structure Motion where
  caseId : Key
  duty : Key
  who : Person
  lodged : Moment
  deriving DecidableEq, Repr
structure Judgment where
  suit : Suit
  number : Key
  date : Moment
  orderInKind : Bool
  motion : Option Motion
  beneficiary : Route
  fair : Bool
  proportionate : Bool
  excludesProfit : Bool
  periodRate : Nat
  advantage : Nat
  start : Nat
  granted : Bool
  unit : Key
  deriving DecidableEq, Repr

def requested (j : Judgment) :=
  j.motion.any fun m => m.who==j.suit.obligation.creditor && m.duty==j.suit.obligation.key &&
    m.caseId==j.number && m.lodged.through j.date
def ordered (p : Policy) (j : Judgment) :=
  let d := j.suit.obligation
  d.debtor != d.creditor && d.key != j.number && decide (0<d.units) &&
    admits p j.suit j.date && j.orderInKind

def assessRate (c : Criterion) (j : Judgment) :=
  j.fair && j.proportionate && j.excludesProfit &&
    (c==Criterion.principles || decide (j.advantage<j.periodRate))
def authorized (p : Policy) (c : Criterion) (j : Judgment) :=
  ordered p j && requested j &&
    (j.beneficiary==Route.creditor j.suit.obligation.creditor) &&
    assessRate c j && decide (0<j.periodRate) && decide (j.date.day≤j.start)
def Authorized (p : Policy) (c : Criterion) (j : Judgment) :=
  j.suit.obligation.debtor≠j.suit.obligation.creditor ∧ j.suit.obligation.key≠j.number ∧
    0<j.suit.obligation.units ∧ Eligible p j.suit j.date ∧ j.orderInKind=true ∧
    (∃ m, j.motion=some m ∧ m.who=j.suit.obligation.creditor ∧ m.duty=j.suit.obligation.key ∧
      m.caseId=j.number ∧ m.lodged.through j.date=true) ∧
    j.beneficiary=.creditor j.suit.obligation.creditor ∧
    j.fair=true ∧ j.proportionate=true ∧ j.excludesProfit=true ∧
    (c=.principles ∨ j.advantage<j.periodRate) ∧ 0<j.periodRate ∧ j.date.day≤j.start

theorem authorized_iff (p c j) : authorized p c j=true ↔ Authorized p c j := by
  cases e : j.motion <;> simp [authorized,Authorized,ordered,admits_iff,requested,e,
    Option.any,assessRate,Bool.and_eq_true,and_assoc]

def horizon (s : Suit) (cut : Nat) :=
  min (min cut ((s.completed.map Moment.day).getD cut)) ((s.closed.map Moment.day).getD cut)
def charge (p c j cut) :=
  if authorized p c j && j.granted then j.periodRate*(horizon j.suit cut-j.start) else 0

theorem charge_iff (p c j cut) : 0<charge p c j cut ↔
    Authorized p c j ∧ j.granted=true ∧ j.start<horizon j.suit cut := by
  cases a : authorized p c j with
  | false => simp [charge,a,← authorized_iff]
  | true =>
    have k : 0<j.periodRate := by
      simp only [authorized,Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.2
    cases b : j.granted <;> simp [charge,← authorized_iff,a,b]
    exact ⟨fun w => by
      apply Classical.byContradiction
      intro h
      rw [show horizon j.suit cut-j.start=0 by omega,Nat.mul_zero] at w
      omega, fun w => Nat.mul_pos k (by omega)⟩

theorem discretion (p c j t) (yes : Authorized p c j) (elapsed : j.start<horizon j.suit t) :
    charge p c {j with granted:=false} t=0 ∧ 0<charge p c {j with granted:=true} t := by
  exact ⟨by simp [charge], (charge_iff ..).mpr ⟨yes,rfl,elapsed⟩⟩

theorem no_motion (p c j t) (h : j.motion=none) : charge p c j t=0 := by
  by_cases k : 0<charge p c j t
  · obtain ⟨⟨_,_,_,_,_,⟨m,z,_⟩,_⟩,_⟩ := (charge_iff ..).mp k
    simp [h] at z
  · omega

theorem stopped (p c j t d) (h : j.suit.completed=some d)
    (endCase : j.suit.closed=none) (onTime : d.day≤t) :
    charge p c j t=charge p c j d.day := by
  have e : horizon j.suit t=horizon j.suit d.day := by simp [horizon,h,endCase];omega
  simp [charge,e]

def penaltyObligation (p : Policy) (c : Criterion) (j : Judgment) (t : Nat) : Bond :=
  ⟨j.number,j.suit.obligation.deal,j.suit.obligation.key,.derived j.number,j.suit.obligation.debtor,
    j.suit.obligation.creditor,.doAct,.money j.unit,charge p c j t⟩

def collect (p : Policy) (c : Criterion) (j : Judgment) (t : Moment) (payments : List (Item Delivery)) : Option Nat := do
  if !Trace.ordered payments || !ordered p j || !j.date.through t ||
      (j.granted && !authorized p c j) then none else
    let b := penaltyObligation p c j t.day
    return b.units-volume b t (payments.filter fun e => decide (j.start<e.time.day))

inductive Link where | separate | excludes deriving DecidableEq, Repr
def ordinary (link : Link) (court : Nat) (i : Incident) (t : Moment) (x : Loss)
    (liable : Bool) (payments : List (Item Delivery)) :=
  if link=.excludes ∧ 0<court then none else demand i t x liable payments
theorem retains (n i t x liable xs) :
    ordinary .separate n i t x liable xs=demand i t x liable xs := by simp [ordinary]
end Dogma.Redress.Nature
