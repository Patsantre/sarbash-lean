import Dogma.DepositGrounds




set_option autoImplicit false
namespace Dogma.Deposit.Presence

def personal (f : Facts) :=
  !f.unable && decide (f.visit.claim.claim.creditor ∈ f.visit.present)

def recipient (f : Facts) := personal f || availableAgent f.visit
theorem receiver (f : Facts) : recipient f=true ↔
    (f.unable=false ∧ f.visit.claim.claim.creditor ∈ f.visit.present) ∨
    ∃ m ∈ f.visit.mandates, Existing f.visit.claim.claim f.visit.moment m ∧
      m.paper.who ∈ f.visit.present := by
  simp [recipient,personal,availableAgent,List.any_eq_true,current_iff]

theorem noPersonal (f : Facts) (u : f.unable=true) : personal f=false := by
  simp [personal,u]

theorem noOne (f : Facts) (h : ground f .incapacity=true) : recipient f=false := by
  obtain ⟨_,_,u,n⟩ := (show f.ready=true ∧ Kind.incapacity∈f.prevents ∧
    f.unable=true ∧ representative f.visit=false by simpa [ground,and_assoc] using h)
  apply Bool.eq_false_iff.mpr
  intro y
  rcases (receiver f).mp y with ⟨a,_⟩|⟨m,i,a,_⟩
  · simp [u] at a
  · have r := (representative_iff ..).mpr ⟨m,i,a⟩
    simp [n] at r

inductive Approach where | physical | capable
  deriving Repr, DecidableEq

def first (r : Approach) (f : Facts) :=
  f.ready && decide (Kind.absence ∈ f.prevents) && properlyLocated f.visit &&
    (if r=.physical then absent f.visit else !recipient f)

theorem literal (f) : first .physical f=ground f .absence := by
  simp [first,ground,Bool.and_assoc]

theorem ordinary (f : Facts) (ok : f.unable=false) :
    first .capable f=ground f .absence := by
  simp [first,ground,recipient,personal,absent,ok,Bool.and_assoc]

def permitsDeposit (r : Approach) (f : File) :=
  byLaw f || (f.basic && usable f.subject f.office.kind f.office.authorizedCourt && first r f.context)

theorem onFile (r f) : permitsDeposit r f=true ↔
    Statutory f ∨ Base f ∧ Available f.subject f.office.kind f.office.authorizedCourt ∧
      f.context.ready=true ∧ Kind.absence ∈ f.context.prevents ∧ Here f.context.visit ∧
      (if r=.physical then NoOne f.context.visit else ¬ recipient f.context=true) := by
  cases r <;> simp [permitsDeposit,byLaw_iff,basic_iff,usable_iff,first,location_iff,absent_iff,
    and_assoc]

theorem reference (f : File) : permitsDeposit .physical f=byLaw f := by
  rw [Bool.eq_iff_iff,onFile,byLaw_iff]
  simp only [if_true,or_iff_left_iff_imp]
  rintro ⟨b,a,r,n,l,z⟩
  exact ⟨b,a,.absence,(ground_iff ..).mp (by
    simp [ground,r,n,location_iff,l,absent_iff,z])⟩

end Dogma.Deposit.Presence
