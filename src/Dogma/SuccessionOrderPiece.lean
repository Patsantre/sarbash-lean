import Dogma.SuccessionOrderTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Dogma.SuccessionOrder.Tests

theorem smaller :
    seek sub (changed (refusal 4 3)) 4=none ∧
    seek sub (changed (refusal 4 3)) 3=cash 3 ∧
    seek sub (changed (refusal 0 3)) 3=none ∧
    seek sub (changed (refusal 9 3)) 3=none ∧
    seek sub (changed (refusal 4 4)) 4=cash 4 ∧
    seek complete5 (changed (refusal 4 3)) 3=none := by decide
end Dogma.SuccessionOrder.Tests
