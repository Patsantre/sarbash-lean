import Dogma.ActiveInterim
import Dogma.ActiveDivisionTests
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.Active.Division.Interim.Tests
open Trials
open Dogma.Plural.Active.Division.Tests (collect)
def splitAt (i : Nat) (who := 21) : Receipt :=
  {collect 12 21 6 with tape:=⟨[],[wire 9 21 6 10 2,wire 10 who 6 10 4]⟩,t:=⟨10,i⟩}
def amount (i p : Nat) :=
  let r := splitAt i
  Single.available r.effect r.priority r.a r.tape r.t p

theorem fork :
    calculate .asReceived (splitAt 2)=some ⟨6,6,0,some ⟨3,[(20,6),(21,6),(22,6)]⟩⟩ ∧
    calculate .finalOnly (splitAt 2)=some ⟨6,6,0,none⟩ ∧
    amount 2 20=some 6 ∧ amount 2 21=some 6 ∧ amount 2 22=some 6 ∧
    calculate .asReceived (splitAt 4)=some ⟨0,12,0,some ⟨3,[(20,12),(21,12),(22,12)]⟩⟩ ∧
    calculate .finalOnly (splitAt 4)=calculate .asReceived (splitAt 4) ∧
    amount 4 20=none ∧ amount 4 21=none ∧ amount 4 22=none ∧
    calculate .asReceived (splitAt 4 22)=none ∧ calculate .finalOnly (splitAt 4 22)=none := by
  repeat' first | apply And.intro | rfl

theorem scopeCheck :
    calculate .asReceived (collect 12 21 5)=some ⟨7,5,0,some ⟨3,[(20,5),(21,5),(22,5)]⟩⟩ ∧
    calculate .asReceived (collect 12 21 13)=some ⟨0,12,1,some ⟨3,[(20,12),(21,12),(22,12)]⟩⟩ ∧
    calculate .asReceived (splitAt 1)=none ∧
    calculate .asReceived {splitAt 2 with terms:=.unknown}=none ∧
    calculate .asReceived {splitAt 2 with terms:=.written [(20,3),(21,2),(22,1)]}=none ∧
    calculate .asReceived {splitAt 2 with p:=22}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Division.Interim.Tests
