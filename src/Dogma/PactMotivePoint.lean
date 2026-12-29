import Dogma.PactMotiveTests
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.PactMotive.Tests
open Personal Personal.Promise Personal.Promise.Triangle
open Personal.Promise.Triangle.Tests (pact free q limited)
open Backing.Schedule.Tests (price)




theorem notPrice :
    examine (free 10) (price 42) cut (some (fromThird 3)) =
      some ⟨.stipulated 1 2 10,none,some (fromThird 3),result18⟩ ∧
    examine (free 100) (price 42) cut (some (fromThird 3)) =
      some ⟨.stipulated 1 2 100,none,some (fromThird 3),result18⟩ ∧
    examine {free 10 with giver:=(free 100).giver} (price 42) cut (some (fromThird 3))=none ∧
    review (free 10) (price 42) cut=none ∧
    review (free 100) (price 42) cut=none := by
  repeat' first | apply And.intro | rfl
end Dogma.PactMotive.Tests
