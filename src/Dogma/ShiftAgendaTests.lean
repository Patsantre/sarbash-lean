import Dogma.ShiftSupport
import Dogma.ProfitStepsBound

set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
set_option autoImplicit false
namespace Dogma.Injury.Preparation.Shift.Tests
open Production (Pact Asset Slot accessible use)
open Plant (Order Link record)

open Redress.Fault.Trials (day)
open Production.Supply (atDate)
def due : Moment := day 3
def seen : Moment := day 7
def pact : Pact := ⟨5,8,11,day 2,day 6,day 4,true⟩
def lathe : Asset := ⟨8,11,due,day 6,true,day 6,true⟩
def cargo : Item Delivery := ⟨91,4,⟨3,1⟩,⟨7,2,5,.thing 12,1⟩⟩
def order : Plant.Order :=
  ⟨⟨5,11,due,day 6⟩,⟨7,4,6,.agreement,2,5,.doAct,.thing 12,1⟩,due,.material 12,
   [cargo],true,true,[pact],[lathe],[],true,⟨130,40,70,10⟩,seen,seen⟩
def machine := Plant.record order pact 51
def staff : Action := ⟨52,order.duty,.plant order.job,5,.measure,day 1,day 2,.yes⟩
def leaseNote : Note := ⟨machine,day 5,.supports,[101]⟩
def skillNote : Note := ⟨staff,day 5,.neutral,[102]⟩
def facts : Case := ⟨order.duty,.plant order.job,due,seen,[machine,staff],.yes,[leaseNote,skillNote]⟩
def links : List Plant.Link := [⟨51,pact⟩]
def steady : Situation := ⟨3,3,5,2,3,0⟩
def newSale : Situation := ⟨2,3,5,1,2,0⟩
def dead : List Situation := [⟨0,3,5,1,2,0⟩,⟨1,3,5,1,2,0⟩,⟨3,2,5,1,2,0⟩]
def markets := steady::newSale::dead
def study : Sample := ⟨order.duty,.plant order.job,[machine,staff],day 5,markets⟩
def adverse := {facts with notes:=[{leaseNote with effect:=.undermines},
                                    {skillNote with effect:=.undermines}]}
def empty := {facts with actions:=[],notes:=[]}
def longPact := {pact with expires:=day 7}
def pair := {order with pact:=[pact,longPact]}
def second := Plant.record pair longPact 53
def two : Case := {facts with actions:=[machine,second],notes:=[leaseNote,⟨second,day 5,.neutral,[103]⟩]}
def own := {lathe with holder:=5,untilTime:=day 4}
def rented := {lathe with fromTime:=day 4}
def shift := {order with equipment:=[own,rented],switches:=[day 4]}
def duringPact := {pact with signed:=⟨3,1⟩}
def duringOrder := {shift with pact:=[duringPact],delivery:=[{cargo with time:=day 6}]}
def duringAct := Plant.record duringOrder duringPact 51
def during : Case := {empty with actions:=[duringAct]}
def duringNote := {leaseNote with action:=duringAct}
def beforeOrder := {duringOrder with pact:=[{duringPact with signed:=due}]}
def beforeAct := {duringAct with occurred:=due}
def before := {during with actions:=[beforeAct]}

def lateList : List Link := [⟨51,duringPact⟩]
def lateFinding : List Finding := [⟨duringPact,duringNote⟩]
def justified := {during with notes:=[duringNote]}
def short := {justified with untilTime:=⟨3,1⟩}
def extended := {justified with untilTime:=day 4}
def timelyNote := {duringNote with action:=beforeAct}
def timely := {before with notes:=[timelyNote]}

theorem tick :
    Plant.assess during duringOrder []=some ([],some 30) ∧
    Plant.assess justified duringOrder []=none ∧
    assess during duringOrder [] []=none ∧
    assess justified duringOrder lateList lateFinding=none ∧
    assess short duringOrder lateList lateFinding=some ([duringNote],some 30) ∧
    assess extended duringOrder lateList lateFinding=some ([duringNote],some 30) ∧
    assess timely beforeOrder [⟨51,{duringPact with signed:=due}⟩]
      [⟨{duringPact with signed:=due},timelyNote⟩]=some ([timelyNote],some 30) := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    atDate (without duringOrder duringPact)=none ∧
    deeds duringOrder=[duringPact] ∧ Plant.actions duringOrder=[] ∧
    assess extended duringOrder [] []=none ∧
    assess extended duringOrder lateList []=none ∧
    assess {extended with notes:=[]} duringOrder lateList lateFinding=none ∧
    assess extended duringOrder [⟨52,duringPact⟩] lateFinding=none ∧
    assess extended {duringOrder with switches:=[day 4,day 5]} lateList lateFinding=
      some ([duringNote],some 30) ∧
    assess extended {duringOrder with switches:=[day 4,day 5],ordinary:=⟨130,40,100,10⟩}
      lateList lateFinding=some ([duringNote],some 0) := by
  repeat' first | apply And.intro | rfl

def twin : List Link := [⟨51,pact⟩,⟨53,longPact⟩]
def swapped : List Link := [⟨51,longPact⟩,⟨53,pact⟩]
def twinFindings : List Finding := [⟨pact,leaseNote⟩,⟨longPact,⟨second,day 5,.neutral,[103]⟩⟩]
theorem deedsMatter :
    Plant.record pair pact 51=Plant.record pair longPact 51 ∧
    Plant.assess two pair swapped=some (two.notes,some 30) ∧
    assess two pair twin twinFindings=some (two.notes,some 30) ∧
    assess two pair swapped twinFindings=none ∧
    assess two pair twin (twinFindings++twinFindings)=none := by
  repeat' first | apply And.intro | rfl

def bad := {facts with notes:=[{leaseNote with time:=day 6},skillNote]}
def neutral := {facts with notes:=[{leaseNote with effect:=.neutral},skillNote]}
def report : List Finding := [⟨pact,leaseNote⟩]
def shiftStudy := {study with bundle:=[duringAct]}
theorem reasons :
    chance markets false=⟨1,5⟩ ∧ chance markets true=⟨2,5⟩ ∧
    stronger adverse study=some true ∧ evidenced adverse study=none ∧
    stronger bad study=some true ∧ evidenced bad study=none ∧
    evidenced bad {study with assessed:=day 6}=some true ∧
    evidenced neutral study=none ∧
    evidenced facts {study with worlds:=[steady]}=some false ∧
    Shift.compare facts order links report study=some ((facts.notes,some 30),some true) ∧
    Shift.compare extended duringOrder lateList lateFinding shiftStudy=
      some (([duringNote],some 30),some true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Preparation.Shift.Tests
