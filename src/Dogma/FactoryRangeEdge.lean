import Dogma.FactoryRangeTests

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

namespace Dogma.Injury.Production.FactoryRange.Tests
open Redress.Fault.Trials (day)

def orderAt (tick cost : Nat) :=
  {joint with equipment:=[brief,tailFrom ⟨4,tick⟩],ordinary:=⟨30,cost,15,5⟩}

theorem shortfallEdge :
    actual (orderAt 0 8) = .ready [day 4] ∧ loss (orderAt 0 8) = none ∧
    actual (orderAt 1 8) = .shortage (day 4) ∧
    loss (orderAt 1 8) = some 12 ∧ loss (orderAt 1 19) = some 1 ∧
    loss (orderAt 1 20) = some 0 ∧ loss (orderAt 1 21) = some 0 ∧
    loss (orderAt 0 20) = none := by decide

end Dogma.Injury.Production.FactoryRange.Tests
