import Dogma.EstimateBeforeView
import Dogma.EstimateBothTests
set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth.Preliminary.Tests
open EstimateBoth.Tests (plan base sheets previous news overdue go exampleAt standard normal concern)

def bare : Match.Two.File :=
  {base with given:=[],x:={base.x with cut:=plan.change,requests:=[],history:=[]}}
def neither : Outline := extract {plan with base:=bare}
def facts (t : Moment) (n : Nat) : Inquiry :=
  ⟨neither,⟨[],[news]⟩,t,sheets t 150 100 n,some (4,plan.change)⟩

def picture (a : Option PartyRisk) : Snapshot :=
  ⟨71,false,false,150,0,0,⟨1,100,⟨false,0,0⟩⟩,a⟩

theorem emptyPlan :
    EstimateBoth.evaluate {go bare with history:=⟨[],[news]⟩}=none ∧
    neither=extract plan ∧
    analyze (facts plan.first 0)=some (picture none) ∧
    analyze (facts plan.change 49)=some (picture (some ⟨4,49,⟨true,51,1⟩⟩)) ∧
    analyze (facts plan.change 50)=some (picture (some ⟨4,50,⟨true,50,0⟩⟩)) := by
  repeat' first | apply And.intro | rfl

def now := facts plan.change 100
def news1 := previous 1 plan.change

theorem conflicting :
    EstimateBoth.evaluate {exampleAt 100 with history:=⟨[],[news1,news]⟩}=
      some (standard ⟨normal,concern,some concern⟩) ∧
    analyze {now with history:=⟨[],[news1,news]⟩}=none ∧
    analyze {facts plan.first 0 with history:=⟨[],[news1,news]⟩}=some (picture none) ∧
    analyze {now with sheets:={now.sheets with candidate:=none}}=none ∧
    analyze {now with sheets:={now.sheets with candidate:=some ⟨5,1,plan.change,100⟩}}=none ∧
    analyze {now with named:=none}=some (picture none) := by
  repeat' first | apply And.intro | rfl

def noWarning := picture (some ⟨4,100,⟨false,0,0⟩⟩)
theorem delayProbe :
    analyze {now with history:=⟨[overdue 3],[]⟩}=some {noWarning with lateHere:=true} ∧
    analyze {now with history:=⟨[overdue 6],[]⟩}=some {noWarning with lateElsewhere:=true} ∧
    analyze {now with history:=⟨[],[]⟩}=some noWarning ∧
    analyze {now with history:=⟨[],[]⟩,sheets:=sheets plan.change 1 100 100}=
      some ⟨71,false,false,1,99,1,⟨1,100,⟨false,0,99⟩⟩,some ⟨4,100,⟨false,0,99⟩⟩⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.EstimateBoth.Preliminary.Tests
