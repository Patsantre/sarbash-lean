import Dogma.WholeLoss
import Dogma.ImpedimentRecordTests
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Dogma.Impediment.Price.Whole.Tests
open Impediment.Trials (picture price sale lost buyer nobody t)
open Record.Tests (start before)
open Surveys.Tests (gone detour)
def work : Bond := {price with object:=.service 55,units:=7}
def gave (n : Nat) : Item Delivery := ⟨9,17,⟨15,1⟩,⟨8,2,3,.service 55,n⟩⟩
def main (n : Nat) := {picture with units:=n}
def trade (n : Nat) (xs : List (Item Delivery)) : Sale := ⟨{sale with b:=main n},work,none,xs⟩
def loss (n : Nat) := {lost with b:=main n}
def check (n : Nat) (xs : List (Item Delivery)) (x := buyer) (v := gone) :=
  retained {start with duty:=main n} {v with duty:=main n} (trade n xs) (loss n) t x

theorem twoUnits :
    Record.retained {start with duty:=main 2} {gone with duty:=main 2}
      (trade 2 [gave 7]) (loss 2) t buyer=none ∧
    check 1 [gave 7]=some (⟨7,0,0⟩,7) ∧ check 2 [gave 7]=some (⟨7,0,0⟩,7) ∧
    check 2 [gave 6]=some (⟨6,1,0⟩,6) ∧ check 2 [gave 8]=some (⟨7,0,1⟩,7) ∧
    check 3 [gave 7] nobody=some (⟨7,0,0⟩,0) ∧
    check 2 [gave 7] ⟨false,false,true⟩=some (⟨7,0,0⟩,0) := by
  repeat' first | apply And.intro | rfl

theorem qualify :
    check 2 [before,gave 7]=none ∧ check 2 [gave 7,gave 7]=none ∧
    check 2 [{gave 7 with time:=lost.when}]=none ∧
    check 2 [{gave 7 with time:=⟨15,3⟩}]=some (⟨0,7,0⟩,0) ∧
    check 2 [{gave 7 with what:={(gave 7).what with giver:=3}}]=some (⟨0,7,0⟩,0) ∧
    check 2 [{gave 7 with what:={(gave 7).what with object:=.service 56}}]=some (⟨0,7,0⟩,0) ∧
    check 2 [gave 7] buyer {gone with complete:=false}=none ∧
    check 2 [gave 7] buyer {gone with permanent:=false}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Impediment.Price.Whole.Tests
