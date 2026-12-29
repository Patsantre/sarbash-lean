import Dogma.InKindNextTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Pair
open Tests

def divided (t : Moment) := issue [delivery 61 ⟨1,8⟩ 10,delivery 37 ⟨2,0⟩ 11,delivery 1 t 12] 2 2 1

theorem inThree :
    tally (divided ⟨6,4⟩)=some (98,1,0,1,0,0,1) ∧
    question (divided ⟨6,4⟩)=evaluated .yes ∧
    question (amend (divided ⟨6,4⟩) {(divided ⟨6,4⟩).second.what with amount:=2})=evaluated .no ∧
    tally (divided ⟨6,6⟩)=some (98,0,0,2,0,0,2) ∧
    question (amend (divided ⟨6,6⟩) {(divided ⟨6,6⟩).second.what with amount:=2})=evaluated .yes := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.InKindNext.Pair
