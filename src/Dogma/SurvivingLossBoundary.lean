import Dogma.SurvivingLossTests


set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
namespace Dogma.Accepted.SurvivingLoss.Tests
open Redress After.Tests

def directed (k currency : Nat) : Terms :=
  {terms with mark := fun _ => ⟨k,currency⟩}
def oneAt (p : Nat) : Wire := {adjacent with time := atPos p}
def paired (p k : Nat) :=
  let xs := [oneAt p]
  joint (first.withRows xs) (another.withRows xs) (atPos 10) (directed k 1)

theorem oneOfTwo :
    paired 7 19 = some (full protectedClaim 2 5 0,full claim23 0 7 0) ∧
    paired 7 23 = some (full protectedClaim 0 7 0,full claim23 2 5 0) ∧
    paired 7 29 = some (full protectedClaim 0 7 0,full claim23 0 7 0) ∧
    paired 5 23 = some (full protectedClaim 0 7 0,full claim23 0 7 0) ∧
    paired 5 19 = some (full protectedClaim 2 5 0,full claim23 0 7 0) := by
  repeat' first | apply And.intro | rfl

theorem justPaid :
    inspect another [oneAt 7] 6 = some (full claim23 0 7 0) ∧
    inspect another [oneAt 7] 7 = some (full claim23 2 5 0) ∧
    inspect another [oneAt 7] 7 (directed 23 2) = some (full claim23 0 7 0) ∧
    inspect another [{oneAt 7 with what:={adjacent.what with recipient:=30}}] 7 =
      some (full claim23 0 7 0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Accepted.SurvivingLoss.Tests
