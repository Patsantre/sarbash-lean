import Dogma.ResaleClaimTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
namespace Dogma.Injury.Replace.ResaleClaim.Split
open Tests
def second (n : Nat) := post 53 4 14 31 6 2 (.money 1) n
theorem split :
    left [pay 7,second 22]=[saleClaim 1] ∧
    left [pay 7,second 23]=[] ∧
    left [other 7,second 23]=[saleClaim 7] ∧
    left [pay 7,Tests.move (second 23) ⟨14,1⟩]=[saleClaim 23] ∧
    left [pay 7,Tests.move (second 23) ⟨13,0⟩]=[] ∧
    left [pay 7, {second 23 with part:=.interest}]=[saleClaim 23] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.ResaleClaim.Split
