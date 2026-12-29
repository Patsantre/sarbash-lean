import Dogma.SuretyThreePartsTests

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000
namespace Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts.Tests



def first19 : Sum3 := ⟨19,0,0⟩
def open80 : Sum3 := ⟨51,0,29⟩
def open79 : Sum3 := ⟨50,0,29⟩

theorem twentyInTwo :
    stats a [fromP 6 rate,fromD 7 first19] = some (open80,80,79,79) ∧
    stats a [fromD 6 rate,fromP 7 first19] = some (open80,80,61,61) ∧
    q [fromP 6 rate,fromD 7 first19] .surety open79 = some true ∧
    q [fromD 6 rate,fromP 7 first19] .surety open79 = some false ∧
    q [fromD 6 rate,fromP 7 first19] .debtor open79 = some true ∧
    stats a [fromD 6 rate,fromP 7 rate] = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts.Tests
