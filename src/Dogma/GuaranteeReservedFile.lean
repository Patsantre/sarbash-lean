import Dogma.GuaranteeReserved
set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Reserved
structure Docket where
  origin : Intake.Dispatch
  mode : Carrier
  rules : List Rule
  marks : List Certificate.Attestation

def paper (x : Docket) : Certificate.Paper :=
  let a := Intake.original x.origin
  ⟨{a with writing:={a.writing with medium:=x.mode}, reservedPowers:=x.rules},x.origin.since⟩


def certified (x : Docket) (p : Initiative) (n : Nat) (cut : Moment) :=
  let g := x.origin.text
  p.edition==paper x && p.issuer==g.parties.guarantor && p.addressee==g.parties.named &&
    Intake.left x.origin p.arrived && g.quantity==Obligations.IndependentGuarantee.Quantity.fixed n && decide (cut.day≤g.last) &&
    Certificate.inspect p.edition p.issuer x.marks .yes
      (Intake.chronology x.origin silent p.arrived) p.arrived==some (Intake.Result.nominal n)

theorem certified_iff (x p n t) :
    certified x p n t=true ↔
    let g := x.origin.text
    p.edition=paper x ∧ p.issuer=g.parties.guarantor ∧ p.addressee=g.parties.named ∧
      Intake.Left x.origin p.arrived ∧ g.quantity=.fixed n ∧ t.day≤g.last ∧
      Certificate.inspect p.edition p.issuer x.marks .yes
        (Intake.chronology x.origin silent p.arrived) p.arrived=some (.nominal n) := by
  simp [certified,Intake.left_iff,and_assoc]

def check (v x p n es cs t) :=
  certified x p n t && granted v p n es cs t
theorem check_iff (v x p n es cs t) : check v x p n es cs t=true ↔
    certified x p n t=true ∧ p.arrived.through t=true ∧
    ∃ r ∈ x.rules, covers n r.scope p.change=true ∧ shape v p r=true ∧
      (∀ k, r.condition=some k → k∈es) ∧
      (r.withAssent=false ∨ ∃ a ∈ cs, valid p t a=true) := by
  simp only [check,Bool.and_eq_true,oneRule]
  by_cases h : certified x p n t=true
  · have e : p.edition.text.reservedPowers=x.rules := by rw [((certified_iff ..).mp h).1]; rfl
    rw [e]
  · simp [h]

theorem default (v) (x : Docket) (p n es cs t) (h : x.rules=[]) :
    check v x p n es cs t=false := by
  apply Bool.eq_false_iff.mpr
  simp [check_iff,h]


def choices (p : Initiative) (letter : Consent) :=
  [[],[Answer.mk p false letter],[Answer.mk p true letter]]
theorem optional (p c b) : ([] ∈ choices p c) ∧ ([Answer.mk p b c] ∈ choices p c) := by
  cases b <;> simp [choices]
theorem noReply (v) (x : Docket) (p n es t) (h : ∀ r ∈ x.rules, r.withAssent=true) :
    check v x p n es [] t=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,check_iff]
  rintro ⟨_,_,r,m,_,_,_,a|⟨z,k,_⟩⟩
  · simp [h r m] at a
  · cases k
end Dogma.Guarantee.Revision.Reserved
