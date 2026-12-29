import Dogma.GuaranteeHarm
import Dogma.GuaranteeLedger




set_option autoImplicit false
namespace Dogma.Guarantee.Main
open Ledger
inductive Contract where | works | sale deriving DecidableEq, Repr
inductive Breach where | unjustifiedCall | lateDelivery deriving DecidableEq, Repr
structure Relation where
  debt : Bond
  kind : Contract
  breach : Breach
structure Refund where
  payment : Key
  fromParty : Person
  toParty : Person
  asset : Asset
  amount : Nat
  received : Bool
structure Course where
  g : Undertaking
  base : Relation
  request : Order
  claim : Item Demand
  payment : Item Payment
  back : Item Refund
  cut : Moment
def belongs (x : Course) :=
  issue .applicant x.g x.base.debt x.request &&
  x.base.debt.basis == .agreement && x.base.breach == .unjustifiedCall &&
  x.claim.deal == x.g.id && called x.g x.claim.what &&
  x.g.issued.through x.claim.time && x.claim.time.earlier x.payment.time &&
  x.claim.uid != x.payment.uid && x.claim.uid != x.back.uid &&
  applyTo x.g x.claim.uid x.cut x.payment &&
  x.payment.what.units == x.claim.what.amount

theorem belongs_iff (x) : belongs x=true ↔
    issue .applicant x.g x.base.debt x.request=true ∧
    x.base.debt.basis=.agreement ∧ x.base.breach=.unjustifiedCall ∧
    x.claim.deal=x.g.id ∧ called x.g x.claim.what=true ∧
    x.g.issued.through x.claim.time=true ∧ x.claim.time.earlier x.payment.time=true ∧
    x.claim.uid≠x.payment.uid ∧ x.claim.uid≠x.back.uid ∧
    applyTo x.g x.claim.uid x.cut x.payment=true ∧
    x.payment.what.units=x.claim.what.amount := by
  simp [belongs,and_assoc]

def reimbursed (x : Course) :=
  x.back.deal == x.g.id && x.payment.uid != x.back.uid &&
  x.back.what.payment == x.payment.uid &&
  x.back.what.fromParty == x.g.parties.principal &&
  x.back.what.toParty == x.g.parties.guarantor &&
  x.back.what.asset == x.g.object && x.back.what.received &&
  x.payment.time.earlier x.back.time && x.back.time.through x.cut &&
  decide (0 < x.back.what.amount ∧ x.back.what.amount ≤ x.payment.what.units)

theorem reimbursed_iff (x) : reimbursed x=true ↔
    x.back.deal=x.g.id ∧ x.payment.uid≠x.back.uid ∧
    x.back.what.payment=x.payment.uid ∧ x.back.what.fromParty=x.g.parties.principal ∧
    x.back.what.toParty=x.g.parties.guarantor ∧ x.back.what.asset=x.g.object ∧
    x.back.what.received=true ∧ x.payment.time.earlier x.back.time=true ∧
    x.back.time.through x.cut=true ∧
    0<x.back.what.amount ∧ x.back.what.amount≤x.payment.what.units := by
  simp [reimbursed,and_assoc]

theorem parties (x : Course) (h : belongs x=true) (r : reimbursed x=true) :
    x.claim.what.byWhom=x.base.debt.creditor ∧
    x.payment.what.beneficiary=x.base.debt.creditor ∧
    x.payment.what.guarantor=x.claim.what.toWhom ∧
    x.back.what.fromParty=x.base.debt.debtor ∧
    x.back.what.toParty=x.payment.what.guarantor ∧
    x.payment.what.call=x.claim.uid ∧ x.back.what.payment=x.payment.uid := by
  obtain ⟨l,_,_,_,c,_,_,_,_,p,_⟩ := (belongs_iff _).mp h
  obtain ⟨_,_,_,_,_,_,_,d,b,_⟩ := (links ..).mp l
  obtain ⟨_,a,g,_⟩ := (called_iff ..).mp c
  obtain ⟨_,u,v,_,_,_,_,z,_⟩ := (post_iff ..).mp p
  obtain ⟨_,_,m,s,t,_⟩ := (reimbursed_iff _).mp r
  exact ⟨a.trans b.symm,v.trans b.symm,u.trans g.symm,s.trans d.symm,t.trans u.symm,z,m⟩

end Dogma.Guarantee.Main
