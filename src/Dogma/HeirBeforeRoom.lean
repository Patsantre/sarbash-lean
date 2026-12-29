import Dogma.HeirBeforeTests
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 10000
namespace Dogma.Personal.Transfer.Heirs.HeirBefore.Tests



def claimBoth (u v : Nat) :=
  (read (single 20) (estateOf 40 0) [p 19 9,k 20 10]).map fun y =>
    (y.left,y.room,allow y ⟨u,v,0,0⟩)

theorem lastRuble :
    claimBoth 1 0 = some (⟨10,1,0,0⟩,1,true) ∧
    claimBoth 0 1 = some (⟨10,1,0,0⟩,1,true) ∧
    claimBoth 1 1 = some (⟨10,1,0,0⟩,1,false) ∧
    view (single 20) forty [p 19 9,k 20 10,p 1 11] =
      some (⟨20,20,0,0⟩,⟨10,0,0,0⟩,0,0) ∧
    view (single 20) forty [p 19 9,k 20 10,k 1 11] =
      some (⟨21,19,0,0⟩,⟨9,1,0,0⟩,0,0) ∧
    view (single 20) forty [p 19 9,k 20 10,k 1 11,p 1 12] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Heirs.HeirBefore.Tests
