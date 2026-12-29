import Dogma.GuaranteeIssuance
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Guarantee.Issuance
open Obligations.IndependentGuarantee
open Certificate (Paper Attestation)

def attested (d : Paper) (i : Person) (xs : List Attestation) (v : Evidence) :=
  Certificate.examine d i xs v==.accepted && accepted d.text

theorem content (d i xs v) : attested d i xs v=true ↔
    Certificate.Verified d i xs v ∧
    (d.text.issuerKind=.bank ∨ d.text.issuerKind=.otherCreditInstitution ∨
      d.text.issuerKind=.commercialOrganization) ∧ Complete d.text := by
  simp only [attested,Bool.and_eq_true,beq_iff_eq,Certificate.verified_iff,byKind]
  cases d.text.issuerKind <;> simp

theorem dated {d i xs v c t n} (h : Certificate.inspect d i xs v c t=some (.nominal n)) :
    attested d i xs v=true ∧ d.text.issueDate.isSome=true ∧
      d.text.validity.isSome=true ∧ d.text.quantity.isSome=true := by
  obtain ⟨a,z,p,_⟩ := (Certificate.nominal ..).mp h
  have u : attested d i xs v=true := by
    simp [attested,Certificate.verified_iff,a,accepted,p]
  obtain ⟨_,_,_,_,_,_,e,_,_,_,_,_,_,q,s,_⟩ := (content ..).mp u
  exact ⟨u,e,s,q⟩

theorem absent (d : Paper) (i xs v c t n f) : Certificate.inspect {d with text:=omit d.text f}
    i xs v c t ≠ some (.nominal n) := by
  intro k
  have x := (dated k).1
  simp [attested,fieldsRequired] at x

def page (kind : Issuer) : Paper := ⟨{bankDoc with issuerKind:=kind},none⟩
def sealed (d : Paper) : Attestation := ⟨d,3,.custom,true⟩
def readPage (d : Paper) (t : Moment) (x : Attestation) :=
  Certificate.inspect d 3 [x] .yes Intake.sent t
def day (k : Issuer) := readPage (page k) ⟨3,1⟩ (sealed (page k))

theorem kinds :
    day .bank=some (.nominal 400) ∧ day .otherCreditInstitution=some (.nominal 400) ∧
    day .commercialOrganization=some (.nominal 400) ∧ day .other=some .otherRegime ∧
    readPage (page .commercialOrganization) ⟨3,1⟩ (sealed (page .bank))=none ∧
    readPage (page .commercialOrganization) ⟨21,1⟩ (sealed (page .commercialOrganization))=
      some .outside := by
  repeat' first | apply And.intro | rfl
def missingName := omit bankDoc .beneficiary
def outside (d : Document Key Person) (other : Option Person) :=
  match d.review other with | .ok (.independent _) => true | _ => false

theorem external :
    accepted missingName=false ∧ outside missingName none=false ∧
    outside missingName (some 1)=true ∧ outside bankDoc (some 7)=false ∧
    outside bankDoc (some 1)=true ∧
    readPage ⟨missingName,none⟩ ⟨3,1⟩ (sealed ⟨missingName,none⟩)=some .badDocument := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Issuance
