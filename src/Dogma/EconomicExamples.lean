import Dogma.EconomicCertainty
import Dogma.InjuryRepairTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Dogma.Injury.Restitution.Trials
open Redress.Fault.Trials (day file yes)
def cash (id key n : Nat) (person:=1) : Item Delivery :=
  ⟨id,17,⟨24,id⟩,⟨key,7,person,.money 9,n⟩⟩
def loss := Work.impact 12 true 7
def channel (r : Reason) (key:=90) (source:=22) : Route :=
  ⟨⟨key,17,source,.statute,7,1,.doAct,.money 9,12⟩,r,false,false,false⟩
def same := channel (.restore (episode loss))
def other := channel (.independent 66 .yes) 91 66
def caseOf (rs : List Route) (es : List (Item Delivery)) : File :=
  ⟨loss,day 25,day 30,rs,es⟩
def f := caseOf [same,other] [cash 1 90 5,cash 2 91 8]
def hurt : Impact :=
  ⟨file true yes yes 6,⟨42,4,7,3,2,day 4,true,8,0⟩,day 5⟩
def entry (n : Nat) : Item Delivery := ⟨90,4,⟨7,1⟩,⟨42,2,3,.money 8,n⟩⟩
def dossier : File := ⟨hurt,day 8,day 9,[],[]⟩
def car := {Value.Repair.Tests.car with happened:=day 4,valued:=day 5}
def repair := {Value.Repair.Tests.repair with role:=.inKind,cost:=0,increase:=30,scheduled:=day 6,known:=day 7}
def plan : Record := ⟨dossier,car,[repair],0,.yes⟩
def p12 : Scenario := ⟨12,0⟩
def p13 : Scenario := ⟨13,0⟩
def paid (n : Nat) : Record := {plan with base:={dossier with entries:=[entry n]}}

def papers : List Sheet := [⟨61,cash 1 90 5⟩,⟨62,cash 2 91 8⟩]
def extra (n : Nat) := caseOf [same,other] [cash 1 90 5,cash 2 91 8,cash 3 26 n]
def second := channel (.restore (episode loss)) 91
def missing := channel (.independent 66 .unknown) 91 66

theorem remedies :
    review .explanation f=some ⟨5,7,0⟩ ∧
    certified .explanation f papers=some ⟨5,7,0⟩ ∧
    certified .explanation f (⟨63,cash 1 90 5⟩::papers)=some ⟨5,7,0⟩ ∧
    certified .explanation f (⟨63,cash 1 90 6⟩::papers)=none ∧
    review .explanation {f with routes:=[same,second]}=some ⟨12,0,1⟩ ∧
    review .explanation {f with routes:=[same,missing]}=none ∧
    review .explanation {f with routes:=[same,same]}=none ∧
    review .explanation {f with entries:=cash 1 90 5::f.entries}=none ∧
    review .explanation {f with routes:=[{same with lawBars:=true},other]}=none ∧
    review .explanation {f with routes:=[{same with termsBar:=true},other]}=none ∧
    review .quotation {f with routes:=[{same with termsBar:=true},other]}=some ⟨5,7,0⟩ ∧
    review .explanation (extra 7)=some ⟨12,0,0⟩ ∧
    review .explanation (extra 8)=some ⟨12,0,1⟩ := by decide

def less (n : Nat) := caseOf [same] [cash 1 90 5,cash 2 26 n]
theorem limits :
    request .explanation f .restore 7=.yes ∧ request .explanation f .restore 8=.no ∧
    request .explanation f .punish 1=.no ∧ request .explanation f .indeterminate 1=.unknown ∧
    request .explanation (less 7) .restore 1=.no ∧
    review .explanation {f with cut:=⟨24,0⟩}=some ⟨0,12,0⟩ ∧
    review .explanation {f with cut:=⟨24,1⟩}=some ⟨5,7,0⟩ ∧
    review .explanation (caseOf [same] [cash 1 90 5 2])=some ⟨0,12,0⟩ ∧
    review .explanation (caseOf [same] [{cash 1 90 5 with what:=⟨90,7,1,.money 8,5⟩}])=some ⟨0,12,0⟩ ∧
    review .explanation (caseOf [channel (.restore {episode loss with event:=27})] [cash 1 90 5])=none := by decide

theorem trade :
    evaluate .explanation plan p12=some ⟨0,12,0⟩ ∧
    evaluate .explanation plan p13=some ⟨0,13,0⟩ ∧
    estimate .explanation plan [p12,p13] 13=.unknown ∧
    estimate .explanation plan [p12,p13] 12=.yes ∧
    estimate .explanation plan [p12] 13=.no ∧
    estimate .explanation plan [p13] 13=.yes ∧
    estimate .explanation plan [] 1=.conflict ∧
    estimate .explanation {plan with opportunity:=.unknown} [p12] 1=.unknown ∧
    estimate .explanation {plan with actions:=[repair,{repair with document:=24}]} [p12] 1=.unknown ∧
    estimate .explanation (paid 5) [p12,p13] 7=.yes ∧
    estimate .explanation (paid 5) [p12,p13] 8=.unknown ∧
    evaluate .explanation (paid 13) p12=some ⟨12,0,1⟩ := by decide
end Dogma.Injury.Restitution.Trials
