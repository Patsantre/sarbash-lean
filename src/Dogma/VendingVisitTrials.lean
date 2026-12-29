import Dogma.VendingBoundary
import Dogma.VendingTests
set_option autoImplicit false
namespace Dogma.Timing.Vending.Visit.Trials
open Vending.Tests (tea paid out)
def machine : Place := .machine 41
def here : Terms := ⟨tea,machine,machine,machine,.yes,false,false,none⟩
def log (xs : List (Item Release)) : File :=
  ⟨tea,{paid with time:=⟨7,2⟩},xs,true⟩
def checkAt (m : Nat) (xs := []) := verdicts here (log xs) ⟨m,3⟩

theorem clock :
    checkAt 7 = [⟨false,false⟩] ∧
    checkAt 8 = [⟨false,false⟩] ∧
    checkAt 9 = [⟨false,true⟩,⟨false,false⟩] ∧
    checkAt 36 = [⟨false,true⟩,⟨false,false⟩] ∧
    checkAt 37 = [⟨false,true⟩] ∧
    checkAt 37 [out 37] = [⟨true,true⟩] ∧
    checkAt 37 [out 8] = [⟨true,false⟩] ∧
    checkAt 37 [out 10] = [⟨true,true⟩,⟨true,false⟩] ∧
    checkAt 37 [out 38] = [⟨false,true⟩] ∧
    checkAt 37 [out 7 1] = [⟨false,true⟩] ∧
    checkAt 37 [out 7 2] = [] ∧
    checkAt 37 [out 7 3] = [⟨true,false⟩] := by
  repeat' first | apply And.intro | rfl

def invoice := {here with expressMinutes:=some 30}
def current := Moment.mk 37 3
theorem special :
    Ordinary here (log []) ∧ Record (log []) current ∧
    ¬Issued (log []) current ∧
    check (log []) current (some 30) = some ⟨false,false⟩ ∧
    check (log []) current (some 29) = some ⟨false,true⟩ ∧
    verdicts invoice (log []) current = [] ∧
    verdicts {here with booking:=true} (log []) current = [] ∧
    verdicts {here with stocked:=.unknown} (log []) current = [] ∧
    verdicts {here with paidAt:=.elsewhere} (log []) current = [] ∧
    verdicts {here with collectAt:=.machine 42} (log []) current = [] ∧
    verdicts here {log [] with complete:=false} current = [] ∧
    verdicts here {log [] with payment:={paid with time:=⟨7,2⟩, what:=⟨tea,79,true⟩}}
      current = [] := by
  refine ⟨(ordinary_iff ..).mp rfl,((ready_iff (log []) current 1).mp rfl).1,?_,?_⟩
  · simp [Issued,log]
  repeat' first | apply And.intro | rfl

theorem allReadings (k : Nat) (lo : 0 < k) (hi : k < 30) :
    check (log []) current (some k) = some ⟨false,true⟩ := by
  apply (check_iff ..).mpr
  exact ⟨special.2.1,lo,by simp [special.2.2.1],by
    simp [Miss,log,current]
    omega⟩

theorem wrongReceipt :
    checkAt 37 [{out 8 with what:=⟨tea,9,true⟩}] = [⟨false,true⟩] ∧
    checkAt 37 [{out 8 with what:=⟨{tea with buyer:=21},7,true⟩}] = [⟨false,true⟩] ∧
    checkAt 37 [{out 8 with what:=⟨tea,7,false⟩}] = [⟨false,true⟩] := by
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Timing.Vending.Visit.Trials
