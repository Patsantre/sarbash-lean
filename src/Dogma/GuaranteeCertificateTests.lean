import Dogma.GuaranteeCertifiedPayment
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 14500
namespace Dogma.Guarantee.Certificate.Trials
open Assignee.Tests Obligations.IndependentGuarantee

def original := fromEdition (edition bank .withConsent)
def attest (d : Paper) (v := Source.pact 3 1) (actor := 3) : Attestation :=
  ⟨d,actor,v,true⟩
def mark := attest original

def check (d : Paper) (who := 3) (items := [mark]) (v := Evidence.yes) :=
  examine d who items v

def assess (d : Paper) (xs := [mark]) (paid := 4) (n := 100) :=
  Certificate.settle d xs .yes case1 control (pack 4) (posted paid n) cut

def revise (f : Document Dogma.Key Dogma.Person → Document Dogma.Key Dogma.Person) :=
  {original with text:=f original.text}
def electronic := revise (fun d => {d with writing:={d.writing with medium:=.electronic}})
def disputed :=
  [revise (fun d => {d with issueDate:=some 2}),
   revise (fun d => {d with secured:=some 12}),
   revise (fun d => {d with principal:=some 6}),
   revise (fun d => {d with beneficiary:=some 4}),
   revise (fun d => {d with quantity:=some (.fixed 99)}),
   revise (fun d => {d with callEvent:=some 17}),
   revise (fun d => {d with assignedSetoff:=.anyFromPrincipal}),
   revise (fun d => {d with requiredFacts:=[19]}),
   revise (fun d => {d with presentation:={}}),
   revise (fun d => {d with returnRequired:=true}),
   revise (fun d => {d with assignment:=.withoutConsent}),
   {original with earliest:=some 5}]

theorem protocol :
    check original=.accepted ∧
    check original 3 [attest original .law]=.accepted ∧
    check original 3 [attest original .custom]=.accepted ∧
    check original 3 [attest original (.pact 3 4)]=.noMethod ∧
    check original 3 [attest original (.pact 4 1)]=.noMethod ∧
    check original 3 [attest original .custom 4]=.noMethod ∧
    check original 3 [{mark with effective:=false}]=.noMethod ∧
    check original 3 [] .unknown=.incomplete ∧
    check original 3 [mark] .unknown=.accepted ∧
    check original 3 [mark] .conflict=.contradictory ∧
    check electronic=.noMethod ∧ check electronic 3 [attest electronic]=.accepted ∧
    check (revise (fun d => {d with writing:={d.writing with medium:=.oral}}))=.oral ∧
    check (revise (fun d => {d with writing:={d.writing with reliableTerms:=false}}))=.unreadable ∧
    check original 4=.noIssuer ∧
    check (revise (fun d => {d with writing:={d.writing with authenticatedIssuer:=some 6}}))=.unconfirmed := by
  repeat' first | apply And.intro | rfl

theorem editionBound :
    assess original=some (4,0,0,100) ∧
    assess original [mark] 4 40=some (4,60,60,40) ∧
    assess original [mark] 1 40=none ∧
    assess original [attest original (.pact 3 4)]=none ∧
    assess original [attest original (.pact 3 4),attest original .custom]=some (4,0,0,100) ∧
    (disputed.all (fun d => check d == .noMethod && (assess d [attest d .law]).isNone))=true := by
  repeat' first | apply And.intro | rfl

def face (p : Paper) (t : Moment) (v := Intake.sent) :=
  Certificate.inspect p 3 [attest p] .yes v t
def another := revise (fun d => {d with issuerKind:=.other})
def noDate := revise (fun d => {d with issueDate:=none})

theorem separation :
    check noDate 3 [attest noDate]=.accepted ∧ face noDate ⟨3,0⟩=some .badDocument ∧
    face original ⟨2,0⟩=some .outside ∧ face original ⟨2,1⟩=some (.nominal 100) ∧
    face original ⟨2,1⟩ Intake.inFile=some .outside ∧
    face another ⟨3,0⟩=some .otherRegime ∧ face electronic ⟨3,0⟩=some (.nominal 100) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Certificate.Trials
