import Dogma.LateRisk
set_option autoImplicit false
namespace Dogma.Redress.Delay

def suit (c : Calendar) : Nature.Suit :=
  ⟨c.debt,c.due,c.debt.answer,none,none,[],false,true,true⟩
def allLive (c : Calendar) (p : Part) (t : Moment) :=
  p.fits c.debt.units && p.members.all (fun i => openAt c i t)
def fullDelay (v : Status) (c : Calendar) (p : Part) (a : Moment) :=
  p.fits c.debt.units && p.members.all (fun i => late v c i a)

def reject (v : Status) (c : Calendar) (p : Part) (a t : Moment) (r : Release.Refusal) :=
  a.through r.received && allLive c p r.received &&
    Release.effective (suit c) t {r with delay:=fullDelay v c p a}

theorem refusal (v c p a t r) : reject v c p a t r=true ↔
    a.through r.received=true ∧ p.lo<p.hi ∧ p.hi≤c.debt.units ∧
    (∀ i, p.lo≤i → i<p.hi → openAt c i r.received=true) ∧
    r.deal=c.debt.deal ∧ r.forKey=c.debt.key ∧ r.byWhom=c.debt.creditor ∧
    r.toWhom=c.debt.debtor ∧ c.due.earlier r.received=true ∧ r.received.through t=true ∧
    (∀ i, p.lo≤i → i<p.hi → late v c i a=true) ∧ r.lossByDelay=true := by
  simp [reject,Release.refusal_iff,suit,allLive,fullDelay,Part.fits,List.all_eq_true,part,and_assoc]
  intro _ h k
  simp [h,k]

def recordEnd (v : Status) (c : Calendar) (p : Part) (a t : Moment) (r : Release.Refusal) :=
  if reject v c p a t r then {c with stops:=(p,r.received)::c.stops} else c

theorem remaining (v c p a t r i d) : openAt (recordEnd v c p a t r) i d=true ↔
    openAt c i d=true ∧ (reject v c p a t r=true → p.covers i=true → d.earlier r.received=true) := by
  cases h : reject v c p a t r <;> cases k : p.covers i <;>
    simp [recordEnd,h,openAt,k,and_assoc,and_left_comm,and_comm]

inductive Scope where | attached | autonomous deriving Repr, DecidableEq

def special (v : Scope) (c : Calendar) (p : Part) (a : Fault.File) (t : Moment)
    (r : Release.Refusal) (l : Loss) :=
  if r.deal==c.debt.deal && r.forKey==c.debt.key && r.byWhom==c.debt.creditor &&
      r.toWhom==c.debt.debtor && r.received.inside a.breach.event t && r.lossByDelay &&
      covers c p r.received && (v==Scope.autonomous || reject .exclusion c p a.breach.event t r) then delayLoss c p a t l
  else none

theorem common (v c p a t r l b) : special v c p a t r l=some b ↔
    r.deal=c.debt.deal ∧ r.forKey=c.debt.key ∧ r.byWhom=c.debt.creditor ∧
    r.toWhom=c.debt.debtor ∧ r.received.inside a.breach.event t=true ∧ r.lossByDelay=true ∧
      covers c p r.received=true ∧ (v=.autonomous ∨ reject .exclusion c p a.breach.event t r=true) ∧
    delayLoss c p a t l=some b := by
  unfold special
  rw [Defects.if_result]; simp [and_assoc]

def total (v c p a t r l) :=
  (special v c p a t r l).orElse (fun _ => delayLoss c p a t l)
theorem one (v c p a t r l) : total v c p a t r l=delayLoss c p a t l := by
  unfold total special
  split <;> cases delayLoss c p a t l <;> rfl


structure LossOfInterest where
  debt : Bond
  observed : Moment
  occurred : Moment
  dueToDelay : Evidence
def independently (c : Calendar) (p : Part) (a : Fault.File) (t : Moment)
    (x : LossOfInterest) (l : Loss) :=
  if x.debt==c.debt && x.occurred.inside a.breach.event x.observed &&
    x.observed.through t && x.dueToDelay==Evidence.yes && covers c p x.occurred then delayLoss c p a t l else none
theorem separately (c p a t x l b) : independently c p a t x l=some b ↔
    x.debt=c.debt ∧ x.occurred.inside a.breach.event x.observed=true ∧
    x.observed.through t=true ∧ x.dueToDelay=.yes ∧ covers c p x.occurred=true ∧
      delayLoss c p a t l=some b := by
  unfold independently
  rw [Defects.if_result];simp [and_assoc]

theorem stillDue (c p a t x l b) (h : independently c p a t x l=some b)
    (n) (part : n ∈ p.members) :
    openAt c n x.occurred=true ∧ lateDebt c n x.occurred=true := by
  have k := ((separately ..).mp h).2.2.2.2.1
  have atLoss := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp k).2 n part
  exact ⟨((debtor_iff ..).mp atLoss).1,atLoss⟩

end Dogma.Redress.Delay
