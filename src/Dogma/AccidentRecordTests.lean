import Dogma.AccidentRecord
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Impediment.Delay.Check
open Redress.Delay
open Redress.Fault.Trials (day)
open Impediment.Trials (picture lost nobody seller sale)
def old := {sale with formed:=day 0}
def event (d : Nat) := {lost with when:=day d}
def calendar : Calendar := ⟨picture,day 2,[],[]⟩
def file := {Redress.Delay.Trials.fault 3 false with breach:=⟨picture,day 3,.missing⟩}
def loss := Redress.Loss.mk 11 17 7 2 3 (day 8) true 1 40
def assess (d : Nat) (r := Reading.tieRemains) :=
  recordOf r .liable old (event d) calendar file (day 8) loss

theorem chronology :
    (delayLoss calendar ⟨0,1⟩ file (day 8) loss).map Bond.units=some 40 ∧
    decideAt .tieRemains old (event 1) (day 8) nobody=some .ended ∧
    assess 1=some (.ended,false,false,false,0) ∧
    assess 3=some (.ended,false,false,false,0) ∧
    assess 4=some (.noPerformance,true,true,true,40) ∧
    assess 4 .oldEnds=some (.ended,true,true,true,40) ∧
    assess 9=none ∧
    recordOf .oldEnds .liable old (event 1) {calendar with debt:={picture with creditor:=8}}
      file (day 8) loss=none ∧
    recordOf .oldEnds .liable old (event 4) {calendar with stops:=[(⟨0,1⟩,day 4)]}
      file (day 8) loss=none := by
  repeat' first | apply And.intro | rfl

def guarantee : Personal.End.Bond := ⟨7,18,2,6,day 1,day 18,day 2,1⟩
def question (g : Personal.End.Bond) (x := nobody) (origin := picture) :=
  support .oldEnds sale lost (day 20) x {} ⟨origin,g⟩ [] (fun _ => true) 0

theorem identities :
    question guarantee=some false ∧
    question {guarantee with lender:=8}=none ∧
    question {guarantee with debt:=9}=none ∧
    question {guarantee with guarantor:=3}=none ∧
    question {guarantee with closes:=day 15}=none ∧
    question guarantee nobody {picture with deal:=18}=none ∧
    question guarantee nobody {picture with object:=.thing 82}=none ∧
    decideAt .oldEnds sale lost (day 20) seller=some .ended ∧
    question guarantee seller=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Delay.Check
