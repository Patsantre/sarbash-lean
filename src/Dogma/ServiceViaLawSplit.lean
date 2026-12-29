import Dogma.ServiceViaLawTests



set_option autoImplicit false
namespace Dogma.ServiceViaLaw.Tests
open ThirdInKind.Tests (present act ledger share divided)

def performed (n : Nat) : Input :=
  ⟨ledger job,{present (act job n 703 2) 810 ⟨2,1⟩ false with limits := divided},some (done n)⟩

theorem crossing :
    left (performed 9) = some 1 ∧ literal (performed 9) = some (share job 9 1) ∧
    left (performed 1) = some 9 ∧ literal (performed 1) = some (share job 1 9) ∧
    left {performed 9 with completed:=some (done 1)} = none ∧
    literal {performed 9 with completed:=some (done 1)} = none ∧
    left (withLimits (performed 9) {divided with greaterBurden:=true}) = some 1 ∧
    literal (withLimits (performed 9) {divided with greaterBurden:=true}) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.ServiceViaLaw.Tests
