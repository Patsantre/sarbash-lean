import Dogma.GrantDualTitleTests
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.GrantDualTitle.Tests

def twin : File := bundle ⟨{first with clause := .atAgreement},{second with clause := .ownership}⟩
def unaccepted33 := {hand33 with taken := false}
def followup := logOf [unaccepted33,addReceipt hand33 5 113,hand34 6]

theorem exchange :
    twin.items = exampleFile.items ∧
    readAt exampleFile 3 = some (open33,open34) ∧
    readAt twin 3 = some ({open33 with owner := 22},{open34 with owner := 11}) ∧
    readAt twin 4 = some (done33,{open34 with owner := 11}) ∧
    readAt twin 5 = readAt exampleFile 5 ∧
    readAt followup 4 = some (open33,open34) ∧
    readAt followup 5 = some (done33,open34) ∧
    readAt followup 6 = some (done33,done34) := by
  repeat' first | apply And.intro | rfl

end Dogma.GrantDualTitle.Tests
