import Dogma.RightBeforeSuretyTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.Personal.RightBeforeSurety.Tests
open Promise.Window (names)

theorem paidPart :
    debt (pay 7 2)=7 ∧
    inspect (pay 7 2) 6=some (.doubtful .exchange) ∧
    claim (pay 7 2) names 5=some (demand 5) ∧
    claim (pay 7 2) names 6=none ∧
    claim (pay 8 2) names 6=some (demand 6) ∧
    claim (pay 8 2) {limited with spent:=1} 6=none ∧
    claim (pay 8 2) {limited with spent:=1} 5=some (demand 5) := by decide
end Dogma.Personal.RightBeforeSurety.Tests
