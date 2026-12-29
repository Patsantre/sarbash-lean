import Dogma.TransferTariffTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
namespace Dogma.Cession.TransferTariff.Tests
theorem oneTooMany :
    view (story 1 3 [one]) = some (⟨0,0,102,104,1,103,1⟩,.usual,some (2,1,1,0)) ∧
    view (story 1 3 [one,two]) = some (⟨0,0,102,104,3,101,0⟩,.usual,some (2,2,0,1)) := by
  constructor <;> rfl
end Dogma.Cession.TransferTariff.Tests
