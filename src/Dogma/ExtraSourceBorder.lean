import Dogma.ExtraSourceTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Dogma.Secondary.Means.Instant.Several.ExtraSource.Border
open Checks


theorem twoOrZero :
    possible .uncovered (banks 0 98 2) 0 = some true ∧
    possible .uncovered (banks 0 98 2) 1 = some false ∧
    possible .uncovered (banks 0 98 2) 2 = some true ∧
    ask .uncovered (banks 0 98 2 .unknown 1) = some .unknown ∧
    ask .uncovered (banks 0 98 2 .yes 1) = some .no ∧
    ask .uncovered (banks 0 98 2 .no 1) = some .yes ∧
    ask .uncovered (banks 0 98 2 .unknown 3) = some .no := by
  repeat' first | apply And.intro | rfl

theorem bothYetNoOne :
    CanAnswer .uncovered (banks 0 98 2) true ∧
    CanAnswer .uncovered (banks 0 98 2) false ∧
    ¬ Limit .uncovered (banks 0 98 2) 1 := by
  obtain ⟨c,p,q⟩ := (unknown_iff .uncovered (banks 0 98 2)).mp twoOrZero.2.2.2.1
  refine ⟨p,q,fun h => ?_⟩
  have one := (limits_iff ..).mpr ⟨c,h⟩
  rw [twoOrZero.2.1] at one
  cases one
end Dogma.Secondary.Means.Instant.Several.ExtraSource.Border
