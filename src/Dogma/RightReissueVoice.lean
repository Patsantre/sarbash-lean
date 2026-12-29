import Dogma.RightReissueTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 29000
namespace Dogma.RightReissue
open Tests
theorem separateVoice :
    summary 12 = [(18,.accessory .restitution 18,0,35,451,451)] ∧
    answerAt 12 12 2 = [(.restitution,18,12,.ineffective,0,0,20)] ∧
    answerAt 12 12 3 = [(.restitution,18,12,.exercised,12,2,18)] ∧
    answerAt 12 11 3 = [(.restitution,18,12,.exercised,11,1,19)] ∧
    answerAt 12 13 3 = [(.restitution,18,12,.ineffective,0,0,20)] := by
  repeat' first | apply And.intro | rfl
end Dogma.RightReissue
