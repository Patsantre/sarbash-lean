import Dogma.DamageMotionTests
set_option autoImplicit false
namespace Dogma.DamageMotion.Edge
open Tests
def certificate (p : Nat) := withLoss {harm with causation:=⟨⟨6,p⟩,.yes⟩}
theorem close :
    ask (certificate 0)=pay 5 ∧
    ask (certificate 1)=.unclear (.proof .causation) ∧
    risk (certificate 1)=.shortfall .causation ∧
    decideCase .reserve (certificate 1) ⟨8,3⟩ .damages=.unclear (.proof .causation) ∧
    fine (certificate 0)=fine (certificate 1) ∧ fine (certificate 1)=fixedFee := by
  repeat' first | apply And.intro | rfl
end Dogma.DamageMotion.Edge
