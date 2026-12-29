import Dogma.GuaranteeEffectBridge
import Dogma.GuaranteeAccordTests
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 24000
namespace Dogma.Guarantee.End.Accord.Window.Example
open Accord.Trials (signed free actual initial)
def part := Ledger.money 1 13 1 8 99
def last (h : Nat) := Ledger.money 2 14 h 8 1
def tick (x : Case) (h : Nat) := {x with history:=[part,last h]}
def after := Moment.mk 21 0

theorem pending :
    assess .term (tick signed 1)=some true ∧
    assess .term (tick signed 2)=none ∧
    assess .term {tick signed 3 with cut:=after}=none ∧
    question .term (tick signed 1)=some (true,100,[]) ∧
    question .term (tick signed 2)=some (true,100,[]) ∧
    question .term (tick signed 3)=some (true,100,[]) ∧
    question .always (tick signed 3)=some (true,100,[]) ∧
    question .term {tick signed 3 with cut:=after}=some (true,100,[]) ∧
    question .term {signed with history:=[part]}=some (false,99,[]) ∧
    question .term {signed with history:=[part],cut:=after}=some (true,99,[]) := by
  repeat' first | apply And.intro | rfl

def whenReturned (h : Nat) := {actual with time:=⟨14,h⟩}
def lateMoney := Ledger.money 2 21 1 8 1

theorem boundary :
    question .term (tick free 3)=some (true,99,[last 3]) ∧
    question .always (tick free 3)=some (true,100,[]) ∧
    question .term {tick signed 3 with items:=[whenReturned 2]}=some (true,99,[last 3]) ∧
    question .term {tick signed 3 with items:=[whenReturned 3]}=some (true,99,[last 3]) ∧
    question .term {tick signed 3 with items:=[whenReturned 4]}=some (true,100,[]) ∧
    question .term {tick signed 3 with cut:=⟨14,2⟩}=some (false,99,[]) ∧
    question .term {signed with history:=[part,lateMoney],cut:=⟨21,1⟩}=some (true,99,[lateMoney]) ∧
    question .term {free with history:=[part,{last 3 with uid:=part.uid}]}=none ∧
    question .term {initial true with history:=[part,last 3]}=some (true,100,[]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.End.Accord.Window.Example
