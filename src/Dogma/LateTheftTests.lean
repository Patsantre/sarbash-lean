import Dogma.LateTheft
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Impediment.Delay.Theft.Tests
open Check (event old file loss)
open Redress.Delay
open Redress.Fault.Trials (day)
open Impediment.Trials (picture)
def observed : Redress.Fault.Finding := ⟨day 5,.yes⟩
def proof : Custody := ⟨picture,3,day 4,observed,⟨observed,observed⟩⟩
def culprit := {file with grade:=some (day 3,.simple)}
def careful := {file with review:=⟨observed,observed⟩}
def result (f := culprit) (p := proof) (u := Onset.liable) (c := Check.calendar) :=
  assess .tieRemains u old (event 4) c f (day 8) loss p
def barrier (k : Nat) : Calendar :=
  {Check.calendar with barriers:=[⟨picture,⟨0,1⟩,day k,day 7,true,false⟩]}
def move (n : Nat) :=
  assess .tieRemains .liable old (event n) Check.calendar culprit (day 8) loss {proof with occurred:=day n}

theorem events :
    result culprit=some (some .culpable,.diligent,.noPerformance,true,true,true,40) ∧
    result culprit proof .late=some (some .culpable,.diligent,.noPerformance,true,true,true,40) ∧
    result file=some (some .burden,.diligent,.noPerformance,true,true,true,40) ∧
    result careful=some (some .diligent,.diligent,.ended,false,false,false,0) ∧
    result careful proof .late=some (some .diligent,.diligent,.noPerformance,true,false,true,40) ∧
    result culprit proof .liable (barrier 4)=some (some .culpable,.diligent,.ended,false,true,false,40) ∧
    result culprit proof .liable (barrier 3)=some (none,.diligent,.ended,false,false,false,0) ∧
    result culprit proof .liable (barrier 5)=result culprit ∧
    move 1=some (none,.diligent,.ended,false,false,false,0) ∧
    move 3=some (none,.diligent,.ended,false,false,false,0) ∧
    (award .independent .liable Check.calendar culprit (day 8) (casualty (event 4) 0 true) loss).map Bond.units=some 40 := by
  repeat' first | apply And.intro | rfl

theorem tie :
    result culprit {proof with occurred:=day 2}=none ∧
    result culprit {proof with item:={picture with object:=.thing 90}}=none ∧
    result culprit {proof with holder:=2}=none ∧
    result culprit {proof with stolen:=⟨day 3,.yes⟩}=none ∧
    result culprit {proof with stolen:=⟨day 9,.yes⟩}=none ∧
    result culprit {proof with review:=⟨observed,⟨day 5,.unknown⟩⟩}=none ∧
    result culprit {proof with review:=⟨⟨day 5,.no⟩,observed⟩}=none ∧
    result {culprit with review:=⟨observed,observed⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Delay.Theft.Tests
