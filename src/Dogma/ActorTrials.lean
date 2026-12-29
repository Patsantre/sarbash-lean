import Dogma.Delegation
set_option autoImplicit false
namespace Dogma.Redress.Actors.Trials
open Fault.Trials (day yes no file)

def debt : Bond := ⟨1,0,2,.agreement,10,20,.doAct,.work 1,100⟩
def fault : Fault.File := {file false no no 5 with breach:=⟨debt,day 5,.defective⟩,wrongful:=⟨day 5,.yes⟩}
def loss : Loss := ⟨6,0,1,20,10,day 5,true,2,40⟩
def act (a b c : Evidence) : Action :=
  ⟨4,⟨30,10,1,0,true,day 5,none⟩,⟨7,0,day 5,⟨1,30,20,.work 1,100⟩⟩,a,b,c⟩
def employee := act .yes .yes .yes
def second := {employee with key:=8,office:={employee.office with staff:=31},happened:={employee.happened with uid:=9,what:={employee.happened.what with giver:=31}}}

def tag : Destination → Nat
  | .party p => p | .absent => 0 | .needFact => 4 | .needLaw => 5 | .conflict => 9


def outsider (i : Incident) (p : Person) (careful : Bool) (endAt : Moment) : Fault.File :=
  let y := if careful then yes else no
  {file false y y endAt.day with breach:=incidentFor i p,wrongful:=⟨i.event,.yes⟩,close:=some endAt}
def amount (z : Destination) (p : Person) :=
  ((onAssumption z fault.breach (outsider fault.breach p false (day 5)) (day 5) loss p).map Bond.units).getD 0
def effects (z : Destination) := [tag z,amount z 10,amount z 30]
def workerRow (a b c) := effects (worker fault.breach (act a b c))
def delegateRow (v : Defects.Reading) (r : Role) (l b : Evidence) := effects (route v 10 30 r l b)
def direct (v : Defects.Reading) :=
  let x := Defects.work
  let y := x.frame.principal
  let p := x.frame.proposal.what.giver
  let f := {fault with breach:=⟨y,x.frame.proposal.time,.defective⟩,wrongful:=⟨x.frame.proposal.time,.yes⟩,close:=some x.asOf}
  let l := {loss with deal:=y.deal,obligation:=y.key,atTime:=x.asOf}
  ((costOf x (.quality v) ⟨.transfer x.frame.proposal,f,y⟩ l y.debtor).map Bond.units,
    (costOf x (.quality v) ⟨.transfer x.frame.proposal,outsider f.breach p false x.asOf,y⟩ l p).map Bond.units)

theorem load :
    workerRow .yes .yes .yes=[10,40,0] ∧ workerRow .yes .yes .no=[0,0,0] ∧
    imputed debt (act .yes .yes .no)=.yes ∧
    workerRow .yes .no .yes=[0,0,0] ∧ workerRow .no .yes .yes=[0,0,0] ∧
    workerRow .unknown .yes .yes=[4,0,0] ∧ workerRow .yes .conflict .yes=[9,0,0] ∧
    worker fault.breach {employee with office:={employee.office with untilTime:=some (day 5)}}=.absent ∧
    worker fault.breach {employee with office:={employee.office with employer:=11}}=.absent ∧
    worker fault.breach {employee with office:={employee.office with deal:=6}}=.absent ∧
    worker fault.breach {employee with office:={employee.office with onDuty:=false}}=.absent ∧
    (joint fault (day 5) [employee,second] loss).map Bond.units=some 40 ∧
    (joint fault (day 5) [second,employee] loss).map Bond.debtor=some 10 ∧
    joint fault (day 5) [employee,employee] loss=none ∧
    joint {fault with review:=⟨yes,yes⟩} (day 5) [employee] loss=none := by
  repeat' first | apply And.intro | rfl

theorem outside :
    direct .context=(some 40,none) ∧ direct .literal=(none,some 40) ∧
    delegateRow .context (.entrusted true) .no .yes=[10,40,0] ∧
    delegateRow .literal (.entrusted true) .no .yes=[30,0,40] ∧
    delegateRow .literal (.entrusted true) .no .no=[10,40,0] ∧
    delegateRow .context (.entrusted false) .yes .no=[30,0,40] ∧
    delegateRow .context (.entrusted true) .unknown .yes=[5,0,0] ∧
    delegateRow .literal (.entrusted true) .unknown .yes=[30,0,40] ∧
    delegateRow .context .voluntary .unknown .yes=[30,0,40] ∧
    delegateRow .context .voluntary .unknown .unknown=[4,0,0] ∧
    delegateRow .context .voluntary .yes .no=[0,0,0] ∧
    Assumption.oweDelivery .delegate debt 30=[debt] := by
  repeat' first | apply And.intro | rfl
theorem differentFile :
    let x := fun p a => onAssumption (.party p) fault.breach a (day 5) loss p
    cost (.party 30) fault (day 5) loss 30=none ∧
    x 30 fault=none ∧ x 30 (outsider fault.breach 30 true (day 5))=none ∧
    (x 30 (outsider fault.breach 30 false (day 5))).map Bond.units=some 40 ∧
    x 20 (outsider fault.breach 20 false (day 5))=none ∧
    x 30 (outsider fault.breach 30 false (day 6))=none ∧
    x 30 (outsider {fault.breach with event:=day 4} 30 false (day 5))=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Actors.Trials
