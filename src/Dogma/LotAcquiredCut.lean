import Dogma.LotAcquiredTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
namespace Dogma.LotAcquired.Cut
open Tests
def atPos (p : Bool) (i : Nat) :=
  let j := sample p [rest 101 7 2]
  brief {j with cut:=⟨7,i⟩}



theorem beforeAndAfter (p : Bool) :
    atPos p 2=none ∧
    atPos p 3=some ([(3,10,⟨6,2⟩),(1,9,⟨7,2⟩)],9,2,2,0,0,20,10) ∧
    brief {sample p with cut:=⟨7,2⟩}=some ([(3,10,⟨6,2⟩)],10,3,2,1,0,15,15) ∧
    evaluate (sample p [rest 101 7 2 2])=none ∧
    evaluate (sample p [rest 101 7 2,rest 101 7 4])=none := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end Dogma.LotAcquired.Cut
