import Dogma.PlantOrdersTests

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace Dogma.Injury.Preparation.PlantOrders.Tests

def possibleTwo (q fee : Nat) :=
  (plans (pair {second with fee} positive) .documented {terms with limit:=q}).any
    (fun z => capacity z == 2)

theorem oneFee :
    possibleTwo 15 7 = true ∧ possibleTwo 14 7 = false ∧
    possibleTwo 15 8 = false ∧ possibleTwo 16 8 = true ∧
    possibleTwo 14 6 = true := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Preparation.PlantOrders.Tests
