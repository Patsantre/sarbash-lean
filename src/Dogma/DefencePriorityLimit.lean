import Dogma.DefencePriorityTests
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
namespace Dogma.DefencePriority.Tests

def exactly (n : Nat) := put later (pendingOffset n) 68



theorem sameNominal :
    ask base (exactly 12) 0 = some ⟨8,0,12,false,68⟩ ∧
    ask base (exactly 12) 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (exactly 13) 12 = none ∧
    ask base (put later (pendingOffset 13) 67) 12 = some ⟨8,12,12,false,67⟩ ∧
    answer base .exhaust (exactly 12) .combined .silent 12 = none ∧
    answer base .complete (exactly 13) .combined .silent 12 = some ⟨8,12,12,false,68⟩ ∧
    ask base (put later (pendingOffset 12) 69) 12 = none ∧
    ask base (put later (pendingOffset 11) 69) 12 = some ⟨8,12,12,false,68⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.DefencePriority.Tests
