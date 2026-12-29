import Dogma.OffsetSourceKindTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
namespace Dogma.Plural.Against.SourceKind.Returned
open Tests
open Timeline.Tests (contributionBy)
def eleven := other 11 [contributionBy 5 12 2,contributionBy 7 11 3]
theorem paymentAfter : obs eleven=some (0,0,11,0,0) ∧ first eleven=some ⟨⟨11,3⟩,[11,12],⟨11,3⟩,⟨22,3⟩⟩ ∧ risk eleven=some (⟨5,3⟩,⟨9,2⟩,⟨3,2⟩) ∧ risk (other 11 [contributionBy 5 12 2,contributionBy 7 11 3] .lender)=risk eleven := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.SourceKind.Returned
