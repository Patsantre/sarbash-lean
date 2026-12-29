import Dogma.GuaranteeCertificate


set_option autoImplicit false
namespace Dogma.Guarantee.Issuance
open Obligations.IndependentGuarantee
set_option maxHeartbeats 3700000
def accepted (d : Document Key Person) :=
  match d.review with | .ok (.independent _) => true | _ => false
def substitute (d : Document Key Person) := {d with issuerKind:=.bank}
def Complete (d : Document Key Person) :=
  d.writing.medium≠.oral ∧ d.writing.reliableTerms=true ∧ d.guarantor.isSome=true ∧
  d.writing.authenticatedIssuer=d.guarantor ∧ d.issueDate.isSome=true ∧
  d.principal.isSome=true ∧ d.beneficiary.isSome=true ∧ d.guarantor≠d.principal ∧
  d.guarantor≠d.beneficiary ∧ d.principal≠d.beneficiary ∧
  d.secured.isSome=true ∧ d.quantity.isSome=true ∧ d.validity.isSome=true ∧ d.callEvent.isSome=true
theorem taken {α β : Type} (p : α) (v : Except Issue α) (f : α → Except Issue β) (h : v=.ok p) :
    (v >>= f)=f p := by rw [h];rfl
theorem eligible_iff (d : Document Key Person) (k : Kind) (eligible : d.issuerKind.independentKind=some k) :
    accepted d=true ↔ Complete d := by
  have no (b : Person → Person → Bool) : d.beneficiary.any (fun named => (none : Option Person).any (b named))=false := by cases d.beneficiary <;> rfl
  have keep : d.beneficiary.orElse (fun _=>none)=d.beneficiary := by cases d.beneficiary <;> rfl
  simp only [accepted,Complete,Document.review,eligible,
    no,keep,Bool.false_eq_true,if_false,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',bne_iff_ne]
  by_cases bad : d.writing.medium=.oral ∨ d.writing.reliableTerms=false
  · rw [if_pos bad]
    rcases bad with a|a <;> simp [a] <;> rfl
  rw [if_neg bad]
  have a := not_or.mp bad
  have t : d.writing.reliableTerms=true := by cases e : d.writing.reliableTerms <;> first | rfl | exact False.elim (a.2 e)
  simp only [a.1,t,ne_eq,not_false_eq_true,true_and]
  cases k : d.guarantor with
  | none => simp [k] <;> rfl
  | some p =>
    rw [taken p] <;> try rfl
    by_cases h : d.writing.authenticatedIssuer=some p
    case neg => simp [h] <;> rfl
    simp only [h,ne_eq,if_neg,not_true_eq_false,not_false_eq_true,if_false,
      Option.isSome_some, true_and]
    cases d.issueDate with
    | none => simp <;> rfl
    | some date =>
      rw [taken date] <;> try rfl
      cases d.principal with
      | none => simp <;> rfl
      | some principal =>
        rw [taken principal] <;> try rfl
        cases d.beneficiary with
        | none => simp <;> rfl
        | some ben =>
          rw [taken ben] <;> try rfl
          by_cases wrong : (p=principal ∨ p=ben) ∨ principal=ben
          · rw [if_pos wrong]
            rcases wrong with (h|h)|h <;> simp [h] <;> rfl
          rw [if_neg wrong]
          simp only [not_or] at wrong
          simp [wrong.1.1,wrong.1.2,wrong.2]
          cases d.secured with
          | none => simp <;> rfl
          | some _ =>
            cases d.quantity with
            | none => simp <;> rfl
            | some _ =>
              cases d.validity with
              | none => simp <;> rfl
              | some _ =>
                cases d.callEvent <;> simp <;> rfl

theorem complete_iff (d : Document Key Person) : accepted (substitute d)=true ↔ Complete d :=
  eligible_iff (substitute d) .bankGuarantee rfl

theorem byKind (d : Document Key Person) :
    accepted d=true ↔ d.issuerKind≠.other ∧ Complete d := by
  cases h : d.issuerKind with
  | other => simp [accepted,direct d h,h]
  | bank => simpa [h] using eligible_iff d .bankGuarantee (by rw [h];rfl)
  | otherCreditInstitution => simpa [h] using eligible_iff d .bankGuarantee (by rw [h];rfl)
  | commercialOrganization => simpa [h] using eligible_iff d .commercialGuarantee (by rw [h];rfl)

theorem fieldsRequired (d : Document Key Person) (f : Field) :
    accepted (omit d f)=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,byKind]
  cases f <;> simp [Complete,omit]

theorem fullBank (d : Document Key Person) (b : d.issuerKind=.bank) :
    accepted d=true ↔ Complete d := by
  have e : substitute d=d := by cases d; simp [substitute] at b ⊢;exact b.symm
  exact e ▸ complete_iff d

theorem present (d : Document Key Person) (f : Field) :
    accepted (substitute (omit d f))=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,complete_iff]
  cases f <;> simp [Complete,omit]

theorem transfer (v : View) (d : Document Key Person) (s : Supplement)
    (issued : accepted (substitute d)=true) (except : d.issuerKind=.other) :
    reconstructed v d s=true ↔ s.voluntary=true ∧ s.purpose=true ∧
      (if v=.inferred then s.creditorInterest=true else s.pact=true) := by
  obtain ⟨m,r,g,t,_,p,b,n,j,k,f,_⟩ := (complete_iff ..).mp issued
  rw [reconstructed_iff]
  simp only [except,m,r,g,t,p,b,Ne.symm n,Ne.symm j,k,f,ne_eq,not_false_eq_true,
    and_true,true_and]
  simp [n.symm,j]



def interest : Evidence → Option Bool
  | .yes | .unknown => some true
  | .no => some false
  | .conflict => none

def applyRule (d : Document Key Person) (will purpose : Bool) (e : Evidence) :=
  if role d.issuerKind==.securityRules && accepted (substitute d) then
    (interest e).map fun k => reconstructed .inferred d ⟨will,purpose,k,false⟩
  else none

theorem issued_iff (d w p e) :
    applyRule d w p e=some true ↔ d.issuerKind=.other ∧ Complete d ∧ w=true ∧ p=true ∧
      (e=.yes ∨ e=.unknown) := by
  have use : (role d.issuerKind==.securityRules && accepted (substitute d))=true ↔
      d.issuerKind=.other ∧ Complete d := by
    simp only [Bool.and_eq_true,beq_iff_eq,(issuer_iff ..).2.2,complete_iff]
  unfold applyRule
  split
  · rename_i h
    obtain ⟨k,a⟩ := use.mp h
    have step (z : Bool) := transfer .inferred d ⟨w,p,z,false⟩ ((complete_iff _).mpr a) k
    cases e <;> simp [interest,k,a,step]
  · rename_i h
    constructor
    · intro r;cases r
    · exact fun f => False.elim (h (use.mpr ⟨f.1,f.2.1⟩))

theorem soleDefect :
    applyRule third true true .yes=some true ∧
    applyRule third true true .unknown=some true ∧
    applyRule third true true .no=some false ∧
    applyRule third true true .conflict=none ∧
    applyRule third true false .yes=some false ∧
    applyRule bankDoc true true .yes=none ∧
    applyRule (omit third .date) true true .yes=none ∧
    reconstructed .inferred (omit third .date) willing=true ∧
    reconstructed .inferred (omit third .debt) willing=false ∧
    reconstructed .separate third willing=false ∧
    (omit third .debt).review=.ok (.suretyRules (omit third .debt)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Issuance
