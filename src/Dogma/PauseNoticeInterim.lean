import Dogma.PauseNoticeTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000
namespace Dogma.Guarantee.Pause.Notice.Interim
open Trial
def partialPay := Ledger.money 325 18 9 8 72
def left (d : Nat) (t : Moment) := observe (pay (agreed d) [partialPay]) t
theorem boundary :
    evaluate (left 18 ⟨18,8⟩) .extinguished=some (73,.wait) ∧
    evaluate (left 18 ⟨18,9⟩) .extinguished=some (1,.wait) ∧
    evaluate (left 18 ⟨19,0⟩) .extinguished=some (1,.ceased) ∧
    evaluate (left 18 ⟨19,0⟩) .submitted=some (1,.pay 1) ∧
    evaluate (left 19 ⟨19,0⟩) .extinguished=some (1,.pay 1) ∧
    evaluate (left 19 ⟨20,0⟩) .extinguished=some (1,.ceased) ∧
    evaluate (pay (left 19 ⟨19,2⟩) [partialPay,lastUnit]) .extinguished=some (0,.paid) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Notice.Interim
