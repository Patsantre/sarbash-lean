import Dogma.RiderTimeTests
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime
open Tests
open Sample (citizen ended expected damage)
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
theorem three :
    amounts (citizen ended) loss Lost.law (expected 3) = pair .void 3 (some 2) ∧
    amounts (citizen ended) loss narrow (expected 3) = pair .void 3 (some 2) ∧
    amounts (citizen damage) fall Lost.law (expected 3) = pair .void 1 (some 4) ∧
    amounts (citizen damage) fall narrow (expected 3) = pair (.agreed .unchanged) 1 (some 5) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime
