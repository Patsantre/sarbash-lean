import Dogma.GuaranteeMainCases
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Guarantee.Main.Initiative
structure Outlay where
  motion : Key
  byWhom : Person
  asset : Asset
  paid : Bool
  amount : Nat

def start (x : Course) (m : Item Motion) :=
  belongs x && reimbursed x && x.back.time.earlier m.time && m.time.through x.cut &&
  m.deal==x.base.debt.deal && m.what.contract==m.deal && m.what.debt==x.base.debt.key &&
  m.what.claimant==x.base.debt.debtor && m.what.respondent==x.base.debt.creditor &&
  m.what.forRefund==x.back.uid &&
    EventKeys.distinct [x.claim.uid,x.payment.uid,x.back.uid,m.uid]

theorem start_iff (x m) : start x m=true ↔
    belongs x=true ∧ reimbursed x=true ∧ x.back.time.earlier m.time=true ∧
    m.time.through x.cut=true ∧ m.deal=x.base.debt.deal ∧ m.what.contract=m.deal ∧
    m.what.debt=x.base.debt.key ∧ m.what.claimant=x.base.debt.debtor ∧
    m.what.respondent=x.base.debt.creditor ∧ m.what.forRefund=x.back.uid ∧
    EventKeys.Unique [x.claim.uid,x.payment.uid,x.back.uid,m.uid] := by
  simp [start,EventKeys.distinct_iff,and_assoc]

def spent (x : Course) (m : Item Motion) (f : Item Outlay) :=
  start x m && f.what.motion==m.uid && f.deal==m.deal && f.what.byWhom==m.what.claimant &&
  f.what.asset==x.payment.what.asset && f.what.paid && decide (0<f.what.amount) &&
  x.back.time.earlier f.time && f.time.through m.time &&
  EventKeys.distinct [f.uid,x.claim.uid,x.payment.uid,x.back.uid,m.uid]
theorem spent_iff (x m f) : spent x m f=true ↔
    start x m=true ∧ f.what.motion=m.uid ∧ f.deal=m.deal ∧
    f.what.byWhom=m.what.claimant ∧ f.what.asset=x.payment.what.asset ∧
    f.what.paid=true ∧ 0<f.what.amount ∧ x.back.time.earlier f.time=true ∧
    f.time.through m.time=true ∧
    EventKeys.Unique [f.uid,x.claim.uid,x.payment.uid,x.back.uid,m.uid] := by
  simp [spent,EventKeys.distinct_iff,and_assoc]

theorem burden (x m f) (h : spent x m f=true) :
    x.payment.what.received=true ∧ m.what.respondent=x.payment.what.beneficiary ∧
    f.what.byWhom=x.back.what.fromParty ∧ f.what.byWhom≠x.payment.what.beneficiary ∧
    x.payment.time.earlier m.time=true ∧ x.back.what.amount<x.back.what.amount+f.what.amount := by
  obtain ⟨s,_,_,u,_,_,q,_⟩ := (spent_iff ..).mp h
  obtain ⟨b,r,e,_,_,_,_,a,c,_⟩ := (start_iff ..).mp s
  obtain ⟨_,y,_,z,_⟩ := parties x b r
  obtain ⟨l,_,_,_,_,_,_,_,_,j,_⟩ := (belongs_iff ..).mp b
  obtain ⟨_,_,_,_,p,_⟩ := (Ledger.post_iff ..).mp j
  obtain ⟨v,_,_,_,_,_,_,d,k,_⟩ := (links ..).mp l
  obtain ⟨_,_,_,_,_,_,_,t,_⟩ := (reimbursed_iff ..).mp r
  refine ⟨p,c.trans y.symm,u.trans (a.trans z.symm),?_,?_,by omega⟩
  · rw [u,a,d,y,k]; exact v
  · rw [Moment.before_iff] at t e ⊢;omega

def test (x : Course) (m : Item Motion) (r : Option Rule) (f : Funding) (u : Nat) :=
  if start x m then possible x m.what r (some f) u else none
theorem separate (x m r f u z) : test x m r f u=some z ↔
    start x m=true ∧ possible x m.what r (some f) u=some z := by
  unfold test
  split <;> simp_all
end Dogma.Guarantee.Main.Initiative
