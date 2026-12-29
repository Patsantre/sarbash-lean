import Dogma.PledgeTermsTests
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3900000
namespace Dogma.Personal.Volume.PledgeTerms.Tests



def withoutInterest (z : Facts) : Case :=
  {form z with cover:={terms with guaranty:=test (fun c => c != .interest)}}

theorem sameSum :
    inspect (withoutInterest facts) allFive = some [result punitive allFive 114] ∧
    inspect (withoutInterest eleven) allFive = some [result .offset allFive 114] ∧
    inspect (withoutInterest facts) {allFive with interest:=0} = some [] ∧
    total (withoutInterest ordinary) = some [110] ∧
    total (withoutInterest {facts with creditDue:=false}) = some [114] ∧
    total (form {facts with creditDue:=false}) = some [114] ∧
    inspect (form {facts with creditDue:=false}) allFive = some [] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Volume.PledgeTerms.Tests
