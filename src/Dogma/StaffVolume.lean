import Dogma.StaffAwardTests


set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Actors.Tasks.Volume
open Fault.Trials (day)
open Tasks.Tests (debt orders roll pack)
open Cause.Tests (fact)

theorem positive (b : Bond) (a : b.conduct=Mode.doAct) (h : substantial b=true) :
    0<b.units := by
  rcases (substantial_iff ..).mp h with p|p
  · rw [a] at p; contradiction
  exact p

theorem actual (v a) (b : Bond) (t e) (k : b.conduct=Mode.doAct) (h : accept v a b t e=some .yes) :
    0<b.units := positive b k ((own ..).mp h).2.2.2.1
theorem award (v a) (f : Fault.File) (t xs l c) (k : f.breach.debt.conduct=Mode.doAct)
    (h : Cause.damages v a f t xs l=some c) : 0<f.breach.debt.units := by
  obtain ⟨_,_,⟨x,_,r⟩⟩ := ((Cause.consequence ..).mp h).1
  exact positive _ k r.2.2.2.1.2.2.2.1

theorem former (f : Fault.File) (t xs l c) (k : f.breach.debt.conduct=Mode.doAct)
    (h : Work.submit f t xs l=some c) : 0<f.breach.debt.units := by
  obtain ⟨_,_,_,_,_,⟨x,_,r⟩,_⟩ := (Work.receipt ..).mp h
  exact positive _ k ((Actors.act ..).mp ((damage ..).mp r).1).2.1

def order (n : Nat) := {debt with units:=n}
def file (n : Nat) := {Actors.Trials.fault with breach:=⟨order n,day 5,.defective⟩}
def book (n : Nat) := {roll with jobs:=orders (order n) 31}
def claim (n m : Nat) :=
  let f := file n
  (Cause.damages .separate (book m) f (day 7)
    [fact pack .yes f.breach] Actors.Trials.loss).map Bond.units

def work (n : Nat) : Action :=
  let a := Actors.Trials.employee
  {a with happened:={a.happened with what:={a.happened.what with object:=.thing 85,units:=n}}}
def oldClaim (n : Nat) :=
  (Work.submit (file n) (day 7) [work n] Actors.Trials.loss).map Bond.units

theorem packing :
    accept .separate (book 0) (order 0) (day 5) pack=none ∧
    accept .separate (book 1) (order 1) (day 5) pack=some .yes ∧
    claim 0 0=none ∧ claim 1 1=some 40 ∧ claim 1 2=none ∧
    oldClaim 0=none ∧ oldClaim 1=some 40 ∧
    substantial {order 0 with conduct:=.abstain}=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Tasks.Volume
