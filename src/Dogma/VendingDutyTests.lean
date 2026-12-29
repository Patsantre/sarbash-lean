import Dogma.VendingDuty
import Dogma.VendingVisitTrials
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Dogma.Timing.Vending.Visit.Duty.Tests
open Visit.Trials
open Vending.Tests (out tea)
def lost := {log [] with complete:=false}
def four := Moment.mk 11 3
def five := Moment.mk 12 3
def term : Award := ⟨tea,.fewMinutesAfter 7 ⟨7,2⟩⟩
theorem fromPayment :
    require here lost ⟨7,1⟩ = none ∧ require here lost ⟨7,2⟩ = some term ∧
    require here lost four = some term ∧ under here lost four 3 = none ∧
    require here (log [out 9]) four = some term ∧
    require invoice (log []) four = none ∧
    require {here with specialPreparation:=true} (log []) four = none ∧
    require here {lost with payment:={lost.payment with what:={lost.payment.what with credited:=false}}} four = none := by
  repeat' first | apply And.intro | rfl

def late : Finding := ⟨false,true⟩
def pending : Finding := ⟨false,false⟩
theorem calibrations :
    combined here (log []) four five [3,5] = [(late,late),(pending,pending)] ∧
    combined here (log [out 11]) four five [3,5] =
      [(⟨true,true⟩,⟨true,true⟩),(⟨true,false⟩,⟨true,false⟩)] ∧
    combined here (log []) ⟨36,3⟩ ⟨37,3⟩ [3,5] = [(late,late),(late,late)] ∧
    checkAt 36 = [late,pending] ∧
    combined here (log [out 37]) ⟨36,3⟩ ⟨37,3⟩ [3,5] =
      [(late,⟨true,true⟩),(late,⟨true,true⟩)] := by
  repeat' first | apply And.intro | rfl

theorem switched :
    ¬ ∃ k ∈ [3,5], under here (log []) four k = some pending ∧
                    under here (log []) five k = some late := by
  rw [← oneTerm,calibrations.1]
  decide

end Dogma.Timing.Vending.Visit.Duty.Tests
