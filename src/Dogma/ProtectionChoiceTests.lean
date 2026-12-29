import Dogma.ProtectionChoice
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Dogma.Redress.Fault.Protection.Check
open Trials (day withFire fire harm no)

def test := withFire true {fire 5 with unavoidable:=no}
def secures (a : File) (n : Nat) := sufficient true n a (day 6) harm
def pact := {test with facts:={test.facts with basis:=.pact 25 .fault}}

theorem covers : Accident test (day 6) harm :=
  ⟨⟨⟨rfl,rfl,rfl⟩,by decide,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,
    (relevant_iff ..).mp rfl,by decide⟩

theorem range (n : Nat) :
    (secures test n=some true ∧ secures (status test false) n=some false) ↔ 0<n ∧ n≤90 := by
  have h := changeOnlyBusiness _ _ _ covers true n
  simpa only [true_and,and_true,show Ground.prevented .text test (day 6)=false from rfl] using h

theorem use :
    secures test 90=some true ∧ secures (status test false) 90=some false ∧
    secures test 0=some true ∧ secures (status test false) 0=some true ∧
    secures test 91=some false ∧ secures (withFire true (fire 5)) 1=some false ∧
    secures pact 1=some false ∧ sufficient false 1 test (day 6) harm=some false ∧
    sufficient true 1 test (day 5) harm=none ∧
    sufficient true 90 test (day 6) {harm with victim:=4}=none ∧
    (award .business .text test (day 6) harm).map (fun z => (z.debtor,z.creditor,z.units))=
      some (2,3,90) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Protection.Check
