import Dogma.SwapKindsTests
namespace Dogma.SwapKinds.Edge
open Tests Exchange Exchange.Dependency
set_option maxHeartbeats 4000000
theorem fiftyNine :
    let x := [sent (goods 60) 59 3 ⟨4,0⟩]
    let last := sent (goods 60) 1 4 ⟨4,1⟩
    atCut supplied false x = some (.fixed 1) ∧
    atCut waiting true x = some (.deferred 60) ∧
    atCut supplied false (x++[last]) = some (.fixed 0) ∧
    atCut waiting true (x++[last]) = some (.fixed 0) ∧
    atCut supplied false (x++[{last with time:=⟨4,2⟩}]) = some (.fixed 1) := by
  repeat' first | apply And.intro | rfl

end Dogma.SwapKinds.Edge
