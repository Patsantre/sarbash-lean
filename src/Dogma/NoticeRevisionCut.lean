import Dogma.NoticeRevisionTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Dogma.Personal.Alert.NoticeRevision.Tests



def originalUntil (d : Moment) := {early with closed:=some d}
def amendedAt (d : Moment) := saving {during with pact:={during.pact with agreed:=d}}

theorem handover :
    test [originalUntil payment,amendedAt payment] = exempt ∧
    test [amendedAt payment,originalUntil payment] = exempt ∧
    test [originalUntil payment,amendedAt ⟨5,0⟩] = none ∧
    test [originalUntil ⟨5,0⟩,amendedAt ⟨5,0⟩] = saved ∧
    test [originalUntil ⟨5,0⟩,amendedAt payment] = base ∧
    test [originalUntil ⟨5,0⟩,amendedAt ⟨5,2⟩] = base := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.NoticeRevision.Tests
