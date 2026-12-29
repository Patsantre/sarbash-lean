import Dogma.AnalogyCarriage
import Dogma.LastStepTests
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Dogma.Priority.LastStep.Allocation.Carriage.Trial
open LastStep.Tests (base b missing one)
def truck : Truck := ⟨5,⟨7,2⟩,true,2,20⟩
def van := {truck with perUnit:=3}
def facts : EvidenceFile := ⟨b,19,15,72,⟨7,2⟩,truck,van⟩
def alter (v : Truck) := {facts with supply:=v}
def pick (v : Truck) := enter base (some (alter v))
def outward := issue facts .supplier
def inward := issue facts .buyer
def first (r : Finding) := {base with law:=fun _ => {missing with similar:=r}}

theorem alternativesAtBorder :
    outward.2=⟨20,10,.doAct,.service 15,5⟩ ∧
    inward.2=⟨10,20,.doAct,.service 15,5⟩ ∧
    pick truck=.considered [outward] ∧
    pick van=.considered [outward,inward] ∧
    pick {van with perUnit:=4}=.considered [inward] ∧
    pick {truck with capacity:=4}=.considered [inward] ∧
    pick {truck with finish:=⟨7,3⟩}=.considered [inward] ∧
    pick {truck with openAccess:=false}=.considered [inward] ∧
    pick {truck with benefit:=10}=.considered [outward] ∧
    pick {truck with benefit:=9}=.considered [inward] := by
  repeat' first | apply And.intro | rfl

theorem priorities :
    enter base none=.missingData ∧
    enter base (some {facts with last:=⟨7,1⟩})=.considered [] ∧
    enter base (some {facts with origin:={b with deal:=8}})=.outside ∧
    enter (first one) (some facts)=.prior (.reached .similar one) ∧
    enter (first .unknown) (some facts)=.prior (.reached .similar .unknown) ∧
    enter {base with law:=fun _ => {missing with principles:=one}} (some facts)=
      .considered [outward] ∧
    enter {base with law:=fun _ => {missing with sale:=one}} (some facts)=
      .prior (.reached .sale one) := by
  repeat' first | apply And.intro | rfl
end Dogma.Priority.LastStep.Allocation.Carriage.Trial
