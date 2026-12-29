import Dogma.CitizenWaitTime



set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share
open Company Redress.Delay
open Company.Hold (Step)

structure Gap where
  start : Moment
  finish : Moment
  deriving Repr, DecidableEq

def ready (f : File) (gs : List Gap) (t : Moment) : Bool :=
  f.p.ready && gs.all fun x => !(x.start.through t && t.earlier x.finish)

def Ready (f : File) (gs : List Gap) (t : Moment) :=
  f.p.ready = true ∧ ∀ x ∈ gs, x.start.through t = true → t.earlier x.finish = false

theorem ready_iff (f gs t) : ready f gs t = true ↔ Ready f gs t := by
  have q (a b : Bool) : (!(a && b)) = true ↔ (a = true → b = false) := by
    cases a <;> cases b <;> decide
  simp only [ready,Ready,List.all_eq_true,Bool.and_eq_true,q]

def avail (f : File) (n : Nat) (t : Moment) :=
  if compatible f n t && openAt f.calendar n t then menu f t else []

theorem steps (f n t s) : s ∈ avail f n t ↔
    Fits f n t ∧ openAt f.calendar n t = true ∧ Right f t ∧
      (s = Step.defer ∨ s = .ask .fromPrincipal ∨ s = .ask .sealed) := by
  unfold avail
  rw [←compatible_iff]
  cases compatible f n t <;> cases openAt f.calendar n t <;> simp [allowed]

theorem deferred (f n t) : Step.defer ∈ avail f n t ↔
    Fits f n t ∧ openAt f.calendar n t = true ∧ Right f t := by simp [steps]

def lateAt (needReady : Bool) (f : File) (gs : List Gap) (n : Nat) (t : Moment) : Option Bool :=
  if compatible f n t then
    some (lateDebt f.calendar n t && !(canDefer f t && (!needReady || ready f gs t)))
  else none

theorem late_iff (b f gs n t z) : lateAt b f gs n t = some z ↔
    Fits f n t ∧ (z = true ↔ Overdue f.calendar n t ∧
      ¬(Right f t ∧ (b = true → Ready f gs t))) := by
  have d : lateDebt f.calendar n t = true ↔ Overdue f.calendar n t := debtor_iff ..
  rw [←compatible_iff,←d,←canDefer_iff,←ready_iff,lateAt]
  cases compatible f n t <;> cases lateDebt f.calendar n t <;> cases canDefer f t <;>
    cases b <;> cases ready f gs t <;> cases z <;> decide

theorem insufficient (b f gs n t) : lateAt b f gs n t = none ↔ ¬ Fits f n t := by
  rw [←compatible_iff,lateAt]
  cases compatible f n t <;> simp

theorem relief (b f gs n t) (fit : Fits f n t) (due : Overdue f.calendar n t) :
    lateAt b f gs n t = some false ↔
      Step.defer ∈ avail f n t ∧ (b = true → Ready f gs t) := by
  simp [late_iff,deferred,fit,due,due.1]

theorem baseCase (f n t) : lateAt true f [] n t = evaluate f n t := by
  simp [lateAt,ready,evaluate]

theorem settled (b f gs n t) (fit : Fits f n t) (done : openAt f.calendar n t = false) :
    avail f n t = [] ∧ lateAt b f gs n t = some false := by
  simp [avail,done,late_iff,fit,Overdue]

end Dogma.Verification.CitizenWait.Share
