import Dogma.SecondarySurplusAt
import Dogma.SecondaryPrefixTests
import Dogma.SecondaryTriedTests
set_option autoImplicit false
set_option maxHeartbeats 7200000
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus.Tests
open Dogma.Secondary.Trials Test
open Prefix.Tests (book)
open Offset.Register (Event)

def a := paid false 12 10 ⟨1,4⟩
def b := paid false 15 11 ⟨2,0⟩
def lastWire (n : Nat) := paid false n 12 ⟨6,2⟩
def extraWire := paid false 2 13 ⟨6,3⟩
def twice := {served with uid:=15,time:=⟨3,3⟩}
def ordinary (xs : List Event) := book (a::b::xs) 73 73
def cashAt (xs : List Event) := amounts {} (ordinary xs) (send 1) .yes (Tried.Tests.path false)
def mixed (xs : List Event) :=
  {book (a::b::served::xs) 73 73 0 facts with papers:=(real facts).papers}
def mixedAt (xs : List Event) := amounts {} (mixed xs) (send 1) .yes (Tried.Tests.path true)

theorem beyond :
    reviewAt {} (ordinary [lastWire 73]) (send 1) .yes=some (.assessed .no) ∧
    reviewAt {} (ordinary [lastWire 74]) (send 1) .yes=none ∧
    cashAt [lastWire 74]=some (⟨27,73,0⟩,⟨0,100,73,0⟩,1) ∧
    cashAt [lastWire 73]=some (⟨27,73,0⟩,⟨0,100,73,0⟩,0) ∧
    cashAt [lastWire 72]=some (⟨27,73,0⟩,⟨1,100,72,0⟩,0) ∧
    cashAt [lastWire 74,extraWire]=some (⟨27,73,0⟩,⟨0,100,73,0⟩,3) ∧
    cashAt [paid true 101 12 ⟨6,2⟩]=none ∧
    cashAt [{lastWire 74 with what:=.payment ⟨7,2,3,.money 1,74⟩}]=none ∧
    cashAt [{lastWire 74 with uid:=10}]=none ∧
    cashAt [{lastWire 74 with time:=cut}]=none := by
  repeat' first | apply And.intro | rfl

theorem realSetOff :
    mixedAt [lastWire 13]=some (⟨27,73,0⟩,⟨30,70,13,30⟩,0) ∧
    mixedAt [lastWire 74]=some (⟨27,73,0⟩,⟨0,70,43,30⟩,31) ∧
    mixedAt [twice,lastWire 74]=mixedAt [lastWire 74] ∧
    mixedAt [twice,lastWire 74,extraWire]=some (⟨27,73,0⟩,⟨0,70,43,30⟩,33) ∧
    mixedAt [twice,lastWire 74,{extraWire with uid:=15}]=none ∧
    amounts {} (mixed [lastWire 74]) (send 1) .unknown (Tried.Tests.path true)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Presentation.Prefix.Surplus.Tests
