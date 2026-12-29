import Dogma.ImpedimentCounter
import Dogma.ImpedimentTrials
set_option autoImplicit false
namespace Dogma.Impediment.Price.Counter.Tests
open Impediment.Trials (sale price cash lost t buyer nobody deal)
def goods := {price with object:=.thing 13,units:=2}
def hand (n : Nat) : Item Delivery := ⟨9,17,⟨15,1⟩,⟨8,2,3,.thing 13,n⟩⟩
def ask (es : List (Item Delivery)) (x := buyer) (c := goods) :=
  evaluate ⟨sale,c,none,es⟩ lost t x
theorem received :
    ask [hand 3]=some (⟨2,0,1⟩,2) ∧ ask [hand 3] nobody=some (⟨2,0,1⟩,0) ∧
    ask [hand 1]=some (⟨1,1,0⟩,1) ∧ ask [cash 2]=some (⟨0,2,0⟩,0) ∧
    ask [{hand 3 with time:=lost.when}]=none ∧
    ask [{hand 3 with time:=⟨15,3⟩}]=some (⟨0,2,0⟩,0) ∧
    ask [{hand 3 with deal:=16}]=some (⟨0,2,0⟩,0) ∧
    ask [{hand 3 with what:={(hand 3).what with recipient:=5}}]=some (⟨0,2,0⟩,0) ∧
    ask [hand 3] buyer {goods with source:=9}=none ∧
    ask [hand 1,hand 1]=none ∧
    evaluate (deal 120006) lost t buyer=some (⟨120000,0,6⟩,120000) ∧
    ask [cash 120006] buyer {price with object:=.money 2}=some (⟨0,120000,0⟩,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Price.Counter.Tests
