import Dogma.StageMaturityTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7200
namespace Dogma.Exchange.Batch.StageMaturity.Tests
open ServiceStage



def shares := record [receipt 4 (cash 2),receipt 5 (cash 3),returned 8 4]

theorem twoPayments :
    availableIds shares.file ⟨7,1⟩=some [2,3] ∧
    availableIds shares.file (day 8)=some [2] ∧
    ask shares.file ⟨7,1⟩ [3,2]=some .pass ∧
    ask shares.file (day 8) [2]=some .pass ∧
    ask shares.file (day 8) [1]=some .early ∧
    ask shares.file (day 8) [3]=some .insufficient ∧
    (evaluate shares (day 8) info [2] 1).map (·.buyer)=some .pass ∧
    (evaluate shares (day 8) info [3] 1).map (·.buyer)=some .insufficient ∧
    (evaluate shares (day 8) none [3] 1).map (·.buyer)=some .insufficient := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Batch.StageMaturity.Tests
