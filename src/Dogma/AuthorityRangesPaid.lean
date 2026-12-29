import Dogma.AuthorityRangesTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace Dogma.Verification.CitizenWait.Share.Ranges.Paid
open Examples (file pay eight)
open Tests (marked volume view ended waiting clear pre)
def several := marked [some ⟨55,66⟩,some ⟨64,70⟩,some ⟨80,82⟩,some ⟨81,90⟩]
def allOn (a b : Nat) := entire several (file false) (pay 60) true eight ⟨a,b⟩
theorem apart :
    Tests.volume several pre=some 0 ∧ Tests.volume several=some 20 ∧
    allOn 55 60=some false ∧ allOn 59 61=some false ∧
    allOn 60 70=some true ∧ allOn 65 69=some true ∧
    allOn 69 71=some false ∧ allOn 79 81=some false ∧ allOn 80 90=some true ∧
    view several 59=some clear ∧ view several 60=some ended ∧
    view several 70=some waiting ∧ view several 90=some waiting ∧
    view several 100=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.CitizenWait.Share.Ranges.Paid
