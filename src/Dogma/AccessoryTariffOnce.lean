import Dogma.AccessoryTariffTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Personal.Transfer.AccessoryTariff.Tests

def lesser : Clause := {original with cap:=9,words:="Единый предел 9 по таблице пропорционально обеим долям."}
def smaller := file lesser



theorem onceOnly :
    step 4 + step 5 = 14 ∧
    summary (received 4 9) [one] = some (4,5,0,.shares ⟨10,9,40,50⟩) ∧
    summary (received 5 9) [one] = some (5,4,0,.shares ⟨10,9,50,40⟩) ∧
    summary (received 4 9) [one] smaller = some (4,5,0,.shares ⟨9,9,36,45⟩) ∧
    summary (received 4 9) [] smaller = none ∧
    summary (received 4 9) [one,one] smaller = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.AccessoryTariff.Tests
