import Dogma.BankLeavesRecord



set_option autoImplicit false
namespace Dogma.Guarantee.BankLeaves.Single
open Certificate (Paper)
open Obligations.IndependentGuarantee (Issuer)

theorem banking (i : Issuer) :
    i.independentKind=some .bankGuarantee ↔ i=.bank ∨ i=.otherCreditInstitution := by
  cases i <;> simp [Issuer.independentKind]

def conclude (x : Act) (s : Reading) (t : Moment) (a : Setting) : Option Declaration := do
  let d ← x.left s t
  if d.text.issuerKind.independentKind=some .bankGuarantee ∧ a.voluntary=.yes ∧ a.aim=.yes ∧
      Issuance.interest a.interest=some true
    then some ⟨[x.step.sender],d,d.text.beneficiary⟩ else none

def Declared (x : Act) (s : Reading) (t : Moment) (a : Setting) (y : Declaration) :=
  x.Origin s t y.body ∧ y.body.text.issuerKind.independentKind=some .bankGuarantee ∧ a.voluntary=.yes ∧ a.aim=.yes ∧
  (a.interest=.yes ∨ a.interest=.unknown) ∧
  y.authors=[x.step.sender] ∧ y.toWhom=y.body.text.beneficiary

theorem reason (v : Evidence) :
    Issuance.interest v=some true ↔ v=.yes ∨ v=.unknown := by
  cases v <;> simp [Issuance.interest]

theorem conclude_iff (x : Act) (s : Reading) (t : Moment) (a : Setting) (y : Declaration) :
    conclude x s t a=some y ↔ Declared x s t a y := by
  erw [conclude,Option.bind_eq_some]
  constructor
  · rintro ⟨d,h,k⟩
    split at k
    · next r =>
      obtain rfl := Option.some.inj k
      exact ⟨(Act.left_iff ..).mp h,r.1,r.2.1,r.2.2.1,(reason ..).mp r.2.2.2,rfl,rfl⟩
    · contradiction
  · cases y with
    | mk us d b =>
      simp only [Declared]
      rintro ⟨h,e,v,u,w,rfl,rfl⟩
      exact ⟨d,(Act.left_iff ..).mpr h,if_pos ⟨e,v,u,(reason ..).mpr w⟩⟩

theorem one (x : Act) (s t a y) (h : conclude x s t a=some y) :
    y.authors=[x.step.sender] ∧ y.body.text.guarantor=some x.step.sender ∧
    y.body.text.writing.medium≠.oral ∧ y.body.text.writing.authenticatedIssuer=some x.step.sender ∧
    (∃ e ∈ x.proof, Certificate.Fits y.body x.step.sender e) := by
  obtain ⟨g,_,_,_,_,w,_⟩ := (conclude_iff ..).mp h
  obtain ⟨_,m,_,i,c,e⟩ := g.2.2.1
  exact ⟨w,i,m,c,e⟩

theorem oneParty (x : Act) (s t a p q r z) :
    conclude x s t {a with advance:=p,pact:=q,assent:=r,laterDraft:=z} =
      conclude x s t a := rfl


theorem scope (x s t a y) :
    Act.conclude x s t a=some y ↔ conclude x s t a=some y ∧ y.body.text.issuerKind=.bank := by
  rw [Act.conclude_iff,conclude_iff]
  constructor
  · rintro ⟨h,k,m⟩
    exact ⟨⟨h,(banking ..).mpr (Or.inl k),m⟩,k⟩
  · exact fun ⟨⟨h,_,m⟩,k⟩ => ⟨h,k,m⟩

theorem formerly {x s t a y} (h : conclude x s t a=some y) :
    Act.conclude x s t a=none ↔ y.body.text.issuerKind=.otherCreditInstitution := by
  have k := (banking ..).mp ((conclude_iff ..).mp h).2.1
  cases o : Act.conclude x s t a with
  | some w =>
    obtain ⟨g,u⟩ := (scope ..).mp o
    obtain rfl := Option.some.inj (g.symm.trans h)
    simp [u]
  | none =>
    rcases k with bad|good
    · rw [(scope ..).mpr ⟨h,bad⟩] at o; contradiction
    · simp [good]

end Dogma.Guarantee.BankLeaves.Single
