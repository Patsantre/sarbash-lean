import Dogma.ClaimByWireDispute
import Dogma.ClaimByWireTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.ClaimByWire.Dispute.Hours
open Tests (outcome q91 note6 note8 deny8 changed d31)
def dispute : Input := {q91 with notes:=[note6,note6,deny8]}
theorem times :
    outcome {q91 with asOf:=⟨6,0⟩}=(some 31,[]) ∧
    outcome {q91 with asOf:=⟨6,1⟩}=(some 31,[(74,74,74,26,74,0)]) ∧
    outcome {dispute with asOf:=⟨8,0⟩}=(some 31,[(74,74,74,26,74,0)]) ∧
    outcome dispute=(none,[]) ∧ outcome {dispute with notes:=[note6,deny8,deny8]}=(none,[]) := by
  repeat' first | apply And.intro | rfl
theorem explicitChoice :
    (examine dispute [note6]).1.results=[] ∧
    (examine dispute [note6]).1.floorByDirect=none ∧
    conditional dispute [note6]=some 31 ∧
    conditional dispute [note6,note6]=some 31 ∧
    conditional dispute [note8]=none ∧
    conditional dispute [deny8]=none ∧
    conditional dispute []=none ∧
    conditional dispute dispute.notes=none ∧
    conditional changed []=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Policy.ClaimByWire.Dispute.Hours
