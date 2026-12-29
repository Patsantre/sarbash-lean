import Dogma.NotifierClueTests
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.NotifierClue.Tests



def vague := letter (single district)
def earlyVague := {vague with delivered:=some before}
def wrongAddressee := {earlyVague with recipient:=2}

theorem simultaneous :
    transfer file [vague,mail] hit = some (.changed hit) ∧
    transfer file [mail,vague] hit = some (.changed hit) ∧
    known file [mail,vague] hit proofDate = some (.changed hit) ∧
    transfer file [earlyVague,mail] hit = some .unknown ∧
    known file [mail,earlyVague] hit proofDate = some .unknown ∧
    known file [wrongAddressee,mail] hit proofDate = some (.changed hit) ∧
    transfer file [wrongAddressee,mail] hit = some (.changed hit) := by
  repeat' first | apply And.intro | rfl

theorem atSameMinute :
    resolve .facts book before pair = none ∧ resolve .facts book hit pair = some 7 ∧
    resolve (.byDate ⟨4,0⟩) book hit pair = none ∧
    resolve (.byDate ⟨4,1⟩) book hit pair = some 7 ∧
    resolve (.byDate ⟨4,1⟩) book before pair = none ∧
    known file [{mail with delivered:=some before}] hit next = some .unknown := by
  repeat' first | apply And.intro | rfl
end Dogma.NotifierClue.Tests
