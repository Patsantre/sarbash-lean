import Dogma.AstreinteKeep
import Dogma.AstreinteGrace
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Preserve.Tests
open Trials (reading)
open Act.Tests (r bank takeAt)
open Choice.Tests (ruling)

def facts (k : Breach) (xs : Cash) : Matter :=
  ⟨⟨Cases.part,⟨7,2⟩,k⟩,⟨7,1⟩,none,⟨11,1⟩,xs⟩
def loss := {Cases.loss with atTime:=⟨8,3⟩}
def fee := bank 56 10 2 11
def pay := {bank 58 10 3 2 with what:={fee.what with forKey:=8,units:=2}}
def result (k : Breach) (xs := []) (e := Evidence.yes) (x := loss) (s := r) :=
  combined reading .principles (facts k xs) s x e
def early (k : Breach) (v : Route) :=
  join reading .principles (ordinary loss .yes) (facts k []) v
def filed := Route.filed ruling.suit ⟨7,3⟩

theorem unchanged :
    early .missing .ordinary=[(.ordinary,some 7)] ∧
    early .missing filed=[(.filed,some 7)] ∧
    early .defective .ordinary=[(.ordinary,some 7)] ∧
    early .defective filed=[(.filed,some 7)] ∧
    early .missing (.filed ruling.suit ⟨7,1⟩)=[] ∧
    early .defective (.filed {ruling.suit with obligation:={Cases.part with key:=56}} ⟨7,3⟩)=[] ∧
    result .missing=[(.decided ⟨0,22,0⟩,some 7)] ∧
    result .defective=result .missing ∧
    result .missing [] .yes loss {r with award:=0}=[(.decided ⟨0,0,0⟩,some 7)] ∧
    result .defective [fee]=[(.decided ⟨11,11,0⟩,some 7)] ∧
    result .missing [fee,pay]=[(.decided ⟨11,11,0⟩,some 5)] ∧
    result .defective [pay]=[(.decided ⟨0,22,0⟩,some 5)] := by
  repeat' first | apply And.intro | rfl

theorem separate :
    result .none=[] ∧ result .missing [fee,fee]=[] ∧
    result .missing [] .conflict=[] ∧ result .missing [fee] .no=[(.decided ⟨11,11,0⟩,none)] ∧
    result .missing [fee] .unknown=[(.decided ⟨11,11,0⟩,none),(.decided ⟨11,11,0⟩,some 7)] ∧
    result .missing [] .yes {loss with id:=22}=[] ∧
    result .missing [] .yes {loss with victim:=9}=[(.decided ⟨0,22,0⟩,none)] ∧
    result .missing [] .yes loss (takeAt 10 4)=[] ∧
    combined reading .principles {(facts .missing []) with given:=(takeAt 10 4).delivered.map Receipt.e}
      (takeAt 10 4) loss .yes=[(.decided ⟨0,11,0⟩,some 7)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Act.Preserve.Tests
