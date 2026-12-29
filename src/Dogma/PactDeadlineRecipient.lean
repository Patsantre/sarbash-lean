import Dogma.PactDeadlineTests
set_option autoImplicit false
namespace Dogma.PactDeadline.Tests
set_option maxHeartbeats 2800000


theorem third :
    account [vote 4 2,vote 3 1] (tape 3 90)=some ⟨0,[(3,90)],0⟩ ∧
    account [vote 4 3,vote 3 1] (tape 3 90)=none ∧
    account [vote 4 3,vote 3 1,vote 2 2] (tape 3 90)=some ⟨0,[(3,90)],0⟩ ∧
    account [vote 4 2,vote 3 1,vote 2 2] (tape 3 90)=some ⟨0,[(3,90)],0⟩ ∧
    account [vote 4 2,vote 3 1,vote 2 2] (tape 3 87)=some ⟨3,[(3,87)],0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.PactDeadline.Tests
