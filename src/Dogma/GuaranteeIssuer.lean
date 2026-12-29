import Dogma.GuaranteeWriting
set_option autoImplicit false
namespace Dogma.Guarantee
open Obligations.IndependentGuarantee

inductive Path where | banking | commercial | securityRules deriving Repr, DecidableEq
def role (i : Issuer) :=
  match i.independentKind with
  | some .bankGuarantee => Path.banking
  | some .commercialGuarantee => .commercial
  | none => .securityRules

theorem issuer_iff (i) :
    (role i=.banking ↔ i=.bank ∨ i=.otherCreditInstitution) ∧
    (role i=.commercial ↔ i=.commercialOrganization) ∧ (role i=.securityRules ↔ i=.other) := by
  cases i <;> decide

theorem direct (d : Document Key Person) (h : d.issuerKind=.other) :
    d.review = .ok (.suretyRules d) := by
  cases u : d.beneficiary <;>
    simp [Document.review,h,u,Issuer.independentKind,Option.any,Option.orElse,
      bind,Except.bind,pure,Except.pure]
  all_goals rw [← u,← h]

inductive View where | inferred | separate deriving Repr, DecidableEq
structure Supplement where
  voluntary : Bool
  purpose : Bool
  creditorInterest : Bool
  pact : Bool



def reconstructed (v : View) (d : Document Key Person) (u : Supplement) :=
  role d.issuerKind == .securityRules && u.voluntary && u.purpose &&
  (if v == .inferred then u.creditorInterest else u.pact) &&
  d.writing.medium != .oral && d.writing.reliableTerms && d.guarantor.isSome &&
  d.writing.authenticatedIssuer == d.guarantor && d.principal.isSome && d.beneficiary.isSome &&
  d.secured.isSome && d.principal != d.beneficiary && d.principal != d.guarantor &&
  d.guarantor != d.beneficiary

theorem reconstructed_iff (v d u) : reconstructed v d u=true ↔
    d.issuerKind=.other ∧ u.voluntary=true ∧ u.purpose=true ∧
    (if v=.inferred then u.creditorInterest=true else u.pact=true) ∧
    d.writing.medium≠.oral ∧ d.writing.reliableTerms=true ∧ d.guarantor.isSome=true ∧
    d.writing.authenticatedIssuer=d.guarantor ∧ d.principal.isSome=true ∧
    d.beneficiary.isSome=true ∧ d.secured.isSome=true ∧ d.principal≠d.beneficiary ∧
    d.principal≠d.guarantor ∧ d.guarantor≠d.beneficiary := by
  cases v <;> simp [reconstructed,(issuer_iff d.issuerKind).2.2,and_assoc]

def third := {bankDoc with issuerKind:=.other}
def willing : Supplement := ⟨true,true,true,false⟩
def instrument (signed : Bool) : Personal.Instrument :=
  {id:=5,debtor:=2,creditor:=1,surety:=3,
    formation:=if signed then .writtenAgreement else .oralAgreement,
    scope:=.specified 11,effectiveFrom:=11}

theorem signs (signed : Bool) : Personal.Founded (instrument signed) ↔
    reconstructed .separate third {willing with pact:=signed}=true := by
  rw [← Personal.founded]
  cases signed
  · constructor
    · intro h
      change (Except.error Obligations.Surety.Issue.invalidWriting : Except _ Unit) = .ok () at h
      cases h
    · intro h
      change false=true at h
      cases h
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

def compare (issuer : Nat) (matchesDebt signed : Bool) (n : Nat) :=
  let d := {third with issuerKind:=(match issuer with | 0 => .other | 1 => .commercialOrganization | _ => .bank), secured:=some (if matchesDebt then 11 else 12)}
  let debt : Personal.Exposure := ⟨11,2,1,n,{},{}⟩
  match d.review with
  | .ok r => match suretyAmount r (instrument signed) debt 14 [] 1 with
    | .ok m => [1,1,m]
    | .error .requiresIndependentRules => [2,4,0]
    | .error .differentInstrument => [1,3,0]
    | .error (.suretyTerms .invalidWriting) => [1,2,0]
    | _ => []
  | _ => []

theorem qualification :
    reconstructed .inferred third willing=true ∧
    reconstructed .separate third willing=false ∧
    reconstructed .inferred (omit third .debt) willing=false ∧
    reconstructed .inferred third {willing with voluntary:=false}=false ∧
    reconstructed .separate third {willing with pact:=true}=true ∧
    (omit third .debt).review=.ok (.suretyRules (omit third .debt)) ∧
    compare 0 true true 420=[1,1,400] ∧ compare 0 true false 420=[1,2,0] ∧
    compare 0 false true 290=[1,3,0] ∧ compare 2 true true 290=[2,4,0] := by
  repeat' first | apply And.intro | rfl

def totals (price paid : Nat) (riskShift : Bool) :=
  (price,if riskShift then 0 else paid)
theorem fee (price paid : Nat) :
    (totals price paid true).1=(totals price paid false).1 ∧
    ((totals price paid true).2≠(totals price paid false).2 ↔ 0 < paid) := by
  simp [totals];omega

end Dogma.Guarantee
