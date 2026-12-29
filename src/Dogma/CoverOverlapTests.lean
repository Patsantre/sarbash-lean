import Dogma.CoverOverlap
import Dogma.CoverReturnTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Redress.Release.Worth.Ending.Joint.Tests
open Ending.Tests (history give)
open Worth.Tests (repay)
open Sign.Tests (pos)

def atCut (held paid : Nat) :=
  cap (Ending.Tests.file held) (history++[{repay paid with time:=pos 9}]) (pos 10)

theorem left :
    atCut 0 10=some ⟨70,71⟩ ∧ atCut 20 10=some ⟨50,71⟩ ∧
    atCut 20 81=some ⟨50,0⟩ ∧ atCut 0 81=some ⟨70,0⟩ ∧
    atCut 0 82=none ∧ atCut 80 10=none ∧
    cap (Ending.Tests.file 20) (history++[give 8 51]) (pos 10)=none ∧
    cap {Ending.Tests.file 0 with record:=none} history (pos 10)=none := by
  repeat' first | apply And.intro | rfl

def feasible (c : Limit) (r d : Nat) := (r,d) ∈ whole c

theorem pairs : feasible ⟨70,71⟩ 70 1 ∧ feasible ⟨70,71⟩ 69 2 ∧
    feasible ⟨70,71⟩ 0 71 ∧ ¬feasible ⟨70,71⟩ 70 2 ∧
    ¬feasible ⟨50,71⟩ 70 1 ∧ feasible ⟨50,71⟩ 50 21 ∧
    ¬feasible ⟨70,0⟩ 70 0 ∧ feasible ⟨70,0⟩ 0 0 ∧
    check ⟨70,71⟩ 10 40=true ∧ ¬feasible ⟨70,71⟩ 10 40 := by
  simp [feasible,range,check]

end Dogma.Redress.Release.Worth.Ending.Joint.Tests
