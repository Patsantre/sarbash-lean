import Dogma.StageExchangeTests

set_option autoImplicit false
namespace Dogma.Exchange.Batch.StageExchange.Tests

def firstTwo (i n : Nat) :=
  file [take 1 (operations [i]),take 2 (done n)]

theorem meet :
    summary (firstTwo 1 1) =
      some (1,1,2,4,some (work 1),some (work 1),some (.fixed 3),some (.fixed 3)) ∧
    summary (firstTwo 2 1) =
      some (1,1,1,4,none,none,some (.fixed 4),some (.fixed 4)) ∧
    summary (firstTwo 1 2) =
      some (1,2,2,3,none,none,some (.fixed 3),some (.fixed 3)) ∧
    summary (firstTwo 2 2) =
      some (1,2,1,3,none,none,some (.fixed 3),some (.fixed 3)) := by
  repeat' first | apply And.intro | rfl

theorem capAfterWork (r : Remedy) :
    choose (firstTwo 2 1) seven 29 .author r 4 = some .allowed ∧
    choose (firstTwo 2 2) seven 29 .author r 4 = some .excluded ∧
    choose (firstTwo 2 2) seven 29 .author r 3 = some .allowed ∧
    choose (firstTwo 2 2) seven 13 .author r 3 = none := by
  cases r <;> repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.StageExchange.Tests
