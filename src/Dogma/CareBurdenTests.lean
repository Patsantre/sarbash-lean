import Dogma.CareBurden
import Dogma.FaultTrials
set_option autoImplicit false
namespace Dogma.Redress.Fault.Allocation.Tests
open Fault.Trials (file missing yes no kept day decideAt delayed)

def read (f : File) (t:=day 8) :=
  (whenKnown .general .business f t,whenKnown .matters .business f t,
   whenKnown .ordinary .business f t,resolve .business .text f t,bearsBurden .business .text f t)
def d := delayed 6 missing
def idOf := some (2,day 4)
def trader := file true yes yes 8
def storing := kept (day 3) .simple

theorem subject :
    read d (day 4)=(none,none,none,.pending,none) ∧
    read d (day 6)=(idOf,idOf,idOf,.pending,none) ∧
    read d=(idOf,idOf,idOf,.burden,some 2) ∧
    read {d with wrongful:=no}=(none,none,none,.lawful,none) ∧
    read {d with wrongful:=⟨day 3,.yes⟩}=(none,none,none,.inconsistent,none) ∧
    read {d with wrongful:=⟨day 9,.yes⟩} (day 10)=(none,none,none,.pending,none) ∧
    read {d with breach:={d.breach with kind:=.none}}=(none,none,none,.lawful,none) ∧
    read {d with breach:={d.breach with kind:=.defective}}=(idOf,idOf,idOf,.burden,some 2) ∧
    read {d with grade:=some (day 7,.simple)}=(idOf,idOf,idOf,.culpable,none) ∧
    read (delayed 6 yes)=(idOf,idOf,idOf,.diligent,none) := by
  repeat' first | apply And.intro | rfl

theorem special :
    read trader=(idOf,none,none,.risk,none) ∧
    read storing=(idOf,idOf,none,.below,none) ∧
    read {storing with grade:=some (day 4,.gross)}=(idOf,idOf,none,.culpable,none) ∧
    read {storing with grade:=none}=(idOf,idOf,none,.pending,none) ∧
    read {storing with grade:=none,review:=⟨yes,yes⟩}=(idOf,idOf,none,.below,none) ∧
    read {storing with grade:=some (day 4,.deliberate)}=(idOf,idOf,none,.culpable,none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Allocation.Tests
