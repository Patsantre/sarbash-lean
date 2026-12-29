import Dogma.VendingTimeAnswer
import Dogma.VendingDutyTests
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Timing.Vending.Visit.Duty.Boundary.Tests
open Visit.Trials
open Vending.Tests (out)
open Duty.Tests (term lost)

def atMinute (n : Nat) (xs : List (Item Release) := []) :=
  consult here (log xs) ⟨7+n,3⟩

theorem twentyNine :
    under here (log [out 36]) ⟨36,3⟩ 29 = some ⟨true,false⟩ ∧
    under here (log [out 36]) ⟨36,3⟩ 3 = some ⟨true,true⟩ ∧
    atMinute 29 [out 36] = some (term,some ⟨true,.needsReading⟩) ∧
    atMinute 29 = some (term,some ⟨false,.needsReading⟩) ∧
    atMinute 30 [out 36] = some (term,some ⟨true,.needsReading⟩) ∧
    atMinute 30 [out 37] = some (term,some ⟨true,.late⟩) ∧
    atMinute 30 = some (term,some ⟨false,.late⟩) := by
  repeat' first | apply And.intro | rfl

theorem receipt :
    consult here lost ⟨7,1⟩ = none ∧
    consult here lost ⟨7,2⟩ = some (term,none) ∧
    consult here lost ⟨37,3⟩ = some (term,none) ∧
    atMinute 0 [out 7 2] = some (term,none) ∧
    atMinute 0 [out 7 3] = some (term,some ⟨true,.clear⟩) ∧
    atMinute 1 = some (term,some ⟨false,.clear⟩) ∧
    atMinute 1 [out 8] = some (term,some ⟨true,.clear⟩) ∧
    atMinute 2 [out 9] = some (term,some ⟨true,.needsReading⟩) ∧
    consult invoice (log []) ⟨37,3⟩ = none := by
  repeat' first | apply And.intro | rfl

theorem wrongReceipt :
    let other := {out 8 with what:={(out 8).what with receipt:=9}}
    atMinute 30 [out 8] = some (term,some ⟨true,.clear⟩) ∧
    atMinute 30 [other] = some (term,some ⟨false,.late⟩) ∧
    atMinute 30 [out 38] = some (term,some ⟨false,.late⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Timing.Vending.Visit.Duty.Boundary.Tests
