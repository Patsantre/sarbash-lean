import Dogma.IncomeCapTests


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.IncomeCap.Tests
open Personal.Promise.Triangle.Tests (q)
theorem twoScopes :
    let xs := [one 31,two 25]
    let s := sale 100 xs
    checkAt (docs 100 (.only lastDue 60)) s xs = some (44,35,some (q 35)) ∧
    checkAt onlyFirst s xs = some (44,9,some (q 9)) ∧
    checkAt ceiling s xs = some (44,44,some (q 40)) ∧
    checkAt (docs 100 (.only lastDue 40)) s xs = none := by
  repeat' first | apply And.intro | rfl
end Dogma.IncomeCap.Tests
