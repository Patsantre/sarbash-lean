import Dogma.AfterClaimTests
set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 20000
namespace Dogma.Guarantee.AfterClaim.Balance
open AfterClaim.Tests
def full : Ceiling.Delay.Judgment := ⟨ask late 40,force,.yes,40⟩
def paid37 (n : Nat) := formula (book false deny [part 37,post n])
def follow := {full with suit:=ask pay 3,awarded:=3}
theorem oneLess :
    sue (paid37 2) late=some (ask late 40) ∧
    sue (paid37 2) pay=some (ask pay 3) ∧ sue (paid37 2) pay .requireDenial = none ∧
    sue (paid37 2) deny .requireDenial = some (ask deny 3) ∧
    enforce (paid37 2) plus full=none ∧ enforce (paid37 2) force full=some 1 ∧
    enforce (paid37 2) force follow=some 1 ∧ enforce (paid37 2) force act=none ∧
    enforce (paid37 3) force full=some 0 ∧
    enforce (paid37 3) force follow=some 0 ∧
    enforce (paid37 4) force follow=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.AfterClaim.Balance
