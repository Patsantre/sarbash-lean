import Dogma.MeansAdditional
set_option autoImplicit false
set_option maxHeartbeats 11200000
namespace Dogma.Secondary.Means.Instant.Add.Probes
open Offset Test Dogma.Secondary.Trials
def choice : Choice := ⟨⟨true,true,false,true⟩,true⟩
def first (j : Nat) (d := Moment.mk 3 2) : Docket :=
  {item 0 (finite facts) with
    papers:=fun i => if i=j then some {paper with uid:=j} else none
    entries:=[{served with what:=.delivery j 2,time:=d}]}

def numbers (a : Docket) (j k : Nat) :=
  (witness clip a cut choice j k).map fun z =>
    (z.1.booked.net,z.1.canOffset,z.2.booked.net,
      z.1.booked.principalLeft,z.2.booked.principalLeft,z.2.booked.oppositeLeft)

theorem freshPaper :
    numbers (first 0) 32 15 = some (30,10,40,70,60,60) ∧
    numbers (first 0) 0 15 = none ∧ numbers (first 0) 32 0 = none ∧
    numbers (first 0) 32 14 = none ∧ numbers (first 0) 32 32 = none ∧
    numbers (first 0 cut) 32 15 = none ∧ numbers (first 31) 0 15 = some (30,10,40,70,60,60) ∧
    covered (first 0 cut) clip = [[70,10,0,60,60,0,0,30]] ∧
    covered (proposed (first 0 cut) cut 32 15 10) clip = [[8]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Add.Probes
