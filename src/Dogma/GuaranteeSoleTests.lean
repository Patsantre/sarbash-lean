import Dogma.GuaranteeSole
set_option autoImplicit false
set_option maxHeartbeats 8700000
set_option maxRecDepth 23000
namespace Dogma.Guarantee.Issuance.Sole.Example
open Certificate (Paper Attestation)
def dispatch : Intake.Dispatch := ⟨bank400,bankDoc.presentation,Sent.send .dispatched 1,.prohibited,none⟩
def stamped (d : Intake.Dispatch) : Paper := ⟨{Intake.original d with issuerKind:=.other},d.since⟩
def writing (p : Paper) : Attestation := ⟨p,3,.law,true⟩
def proceed (d : Intake.Dispatch) (t : Moment) : File :=
  ⟨stamped d,d,[writing (stamped d)],.yes,t,true,true,.unknown⟩
def now : Moment := ⟨2,1⟩
def original := proceed dispatch now
def reversed := {dispatch with text:={bank400 with issued:=⟨25,1⟩},step:={dispatch.step with atTime:=⟨25,1⟩}}

theorem date :
    doc original=third ∧ nominal original=some 400 ∧
    nominal (proceed dispatch ⟨2,0⟩)=none ∧
    nominal (proceed dispatch ⟨20,1⟩)=some 400 ∧
    nominal (proceed dispatch ⟨21,0⟩)=none ∧
    nominal (proceed {dispatch with step:=Sent.send .prepared 1} now)=none ∧
    doc (proceed reversed ⟨25,1⟩)={third with issueDate:=some 25} ∧
    applyRule {third with issueDate:=some 25} true true .yes=some true ∧
    nominal {proceed reversed ⟨25,1⟩ with interest:=.yes}=none ∧
    (doc (proceed reversed ⟨25,1⟩)).review=.ok (.suretyRules {third with issueDate:=some 25}) := by
  repeat' first | apply And.intro | rfl

theorem realIssuer :
    nominal {original with methods:=[]}=none ∧
    nominal {original with methods:=[writing ⟨bankDoc,none⟩]}=none ∧
    nominal {original with methods:=[{writing original.paper with author:=2}]}=none ∧
    nominal {original with methods:=[{writing original.paper with rule:=.pact 3 1}]}=some 400 ∧
    nominal {original with methods:=[{writing original.paper with rule:=.pact 3 2}]}=none ∧
    nominal {original with interest:=.conflict}=none ∧
    nominal {original with interest:=.no}=none ∧ nominal {original with interest:=.yes}=some 400 ∧
    nominal {original with purpose:=false}=none ∧ nominal {original with will:=false}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Issuance.Sole.Example
