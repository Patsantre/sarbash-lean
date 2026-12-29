import Dogma.GuaranteeInitiative
import Dogma.GuaranteeAutonomy
import Dogma.GuaranteeBridge




set_option autoImplicit false
namespace Dogma.Guarantee.Main.AfterBurden



structure Opening where
  g : Undertaking
  debt : Bond
  kind : Contract
  request : Order
  claim : Item Demand
  payment : Item Ledger.Payment

def front (x : Course) : Opening :=
  ⟨x.g,x.base.debt,x.base.kind,x.request,x.claim,x.payment⟩

def course (o : Opening) (b : Item Refund) (t : Moment) (v : Breach) : Course :=
  ⟨o.g,⟨o.debt,o.kind,v⟩,o.request,o.claim,o.payment,b,t⟩

theorem rebuild (x : Course) : course (front x) x.back x.cut x.base.breach = x := rfl

def paid (o : Opening) (t : Moment) :=
  issue .applicant o.g o.debt o.request && o.debt.basis == .agreement &&
  Unified.monetary o.g.object && o.claim.deal == o.g.id && called o.g o.claim.what &&
  o.g.issued.through o.claim.time && o.claim.time.earlier o.payment.time &&
  o.claim.uid != o.payment.uid && Ledger.applyTo o.g o.claim.uid t o.payment &&
  o.payment.what.units == o.claim.what.amount

def Paid (o : Opening) (t : Moment) : Prop :=
  issue .applicant o.g o.debt o.request = true ∧ o.debt.basis = .agreement ∧
  (∃ c, o.g.object = .money c) ∧ o.claim.deal = o.g.id ∧ called o.g o.claim.what = true ∧
  o.g.issued.through o.claim.time = true ∧ o.claim.time.earlier o.payment.time = true ∧
  o.claim.uid ≠ o.payment.uid ∧ Ledger.applyTo o.g o.claim.uid t o.payment = true ∧
  o.payment.what.units = o.claim.what.amount

theorem paid_iff (o t) : paid o t = true ↔ Paid o t := by
  simp [paid, Paid, Unified.currency, and_assoc]

theorem old_domain (x : Course) :
    (belongs x = true ∧ Unified.monetary x.g.object = true) ↔
    Paid (front x) x.cut ∧ x.base.breach = .unjustifiedCall ∧ x.claim.uid ≠ x.back.uid := by
  rw [belongs_iff, Unified.currency]
  simp only [Paid, front]
  exact ⟨fun ⟨⟨i,a,j,d,c,g,e,u,v,p,n⟩,m⟩ => ⟨⟨i,a,m,d,c,g,e,u,p,n⟩,j,v⟩,
    fun ⟨⟨i,a,m,d,c,g,e,u,p,n⟩,j,v⟩ => ⟨⟨i,a,j,d,c,g,e,u,v,p,n⟩,m⟩⟩



structure Position where
  uid : Key
  contract : Deal
  debt : Key
  claimant : Person
  respondent : Person
  payment : Key
  relief : Relief
  plea : Autonomy.Objection
  disputes : Bool

def addresses (o : Opening) (a : Position) :=
  a.contract == o.debt.deal && a.debt == o.debt.key &&
  a.claimant == o.debt.debtor && a.respondent == o.debt.creditor

def Addresses (o : Opening) (a : Position) :=
  a.contract = o.debt.deal ∧ a.debt = o.debt.key ∧
  a.claimant = o.debt.debtor ∧ a.respondent = o.debt.creditor

theorem addresses_iff (o a) : addresses o a = true ↔ Addresses o a := by
  simp [addresses, Addresses, and_assoc]

def kept (o : Opening) (a : Position) :=
  addresses o a && a.plea.source == .main && a.plea.principalPlea

theorem kept_iff (o a) : kept o a = true ↔
    Addresses o a ∧ a.plea.source = .main ∧ a.plea.principalPlea = true := by
  simp [kept, addresses_iff, and_assoc]



theorem separate_plea (o a due answer) (k : kept o a = true)
    (h : answer ∈ Autonomy.outcomes .text a.plea due) :
    answer.1 = true ∧ (a.plea.fact ∉ a.plea.clause → answer.2 = due) := by
  obtain ⟨_,_,e⟩ := (kept_iff ..).mp k
  obtain ⟨_,_,p,w⟩ := (Autonomy.joint ..).mp h
  refine ⟨p.trans e,fun absent => ?_⟩
  rcases w with ⟨y,_⟩ | ⟨_,n⟩
  · simp [Autonomy.eligible, absent] at y
  · exact n



structure Shift where
  bearer : Person
  against : Person
  since : Moment
  deriving DecidableEq, Repr

def shift (o : Opening) (t : Moment) : Option Shift :=
  if paid o t then some ⟨o.debt.debtor,o.debt.creditor,o.payment.time⟩ else none

theorem payment_parties {o t} (h : Paid o t) :
    o.debt.debtor = o.g.parties.principal ∧ o.debt.creditor = o.g.parties.named ∧
    o.payment.what.guarantor = o.g.parties.guarantor ∧
    o.payment.what.beneficiary = o.debt.creditor ∧ o.payment.what.received = true ∧
    o.payment.time.through t = true ∧ o.debt.debtor ≠ o.debt.creditor ∧
    o.payment.what.call = o.claim.uid ∧ 0 < o.payment.what.units := by
  obtain ⟨i,_,_,_,_,_,_,_,p,_⟩ := h
  obtain ⟨u,_,_,_,_,_,_,a,b,_⟩ := (links ..).mp i
  obtain ⟨_,g,n,_,r,_,e,k,s⟩ := (Ledger.post_iff ..).mp p
  exact ⟨a,b,g,n.trans b.symm,r,e,by rw [a,b]; exact u,k,s⟩

theorem shift_iff (o t z) : shift o t = some z ↔
    Paid o t ∧ z = ⟨o.g.parties.principal,o.payment.what.beneficiary,o.payment.time⟩ := by
  unfold shift
  split
  · next h =>
    obtain ⟨a,_,_,b,_⟩ := payment_parties ((paid_iff ..).mp h)
    simp [← paid_iff, h, a, b, eq_comm]
  · next h => simp [← paid_iff, h]

def mayDefend (o : Opening) (a : Position) (t : Moment) :=
  paid o t && a.payment == o.payment.uid && kept o a && a.disputes

def Opportunity (o : Opening) (a : Position) (t : Moment) :=
  Paid o t ∧ a.payment = o.payment.uid ∧ Addresses o a ∧ a.plea.source = .main ∧
  a.plea.principalPlea = true ∧ a.disputes = true

theorem defense_iff (o a t) : mayDefend o a t = true ↔ Opportunity o a t := by
  simp [mayDefend, Opportunity, paid_iff, kept_iff, and_assoc]


def filed (o : Opening) (a : Position) (s t : Moment) :=
  paid o t && addresses o a && a.payment == o.payment.uid &&
  EventKeys.distinct [o.claim.uid,o.payment.uid,a.uid] &&
  o.payment.time.earlier s && s.through t

theorem filed_iff (o a s t) : filed o a s t = true ↔
    Paid o t ∧ Addresses o a ∧ a.payment = o.payment.uid ∧
    EventKeys.Unique [o.claim.uid,o.payment.uid,a.uid] ∧
    o.payment.time.earlier s = true ∧ s.through t = true := by
  simp [filed, paid_iff, addresses_iff, EventKeys.distinct_iff, and_assoc]



def motion (a : Position) (b : Item Refund) (s : Moment) : Item Motion :=
  ⟨a.uid,a.contract,s,⟨a.contract,a.debt,a.claimant,a.respondent,b.uid,a.relief⟩⟩

theorem old_interval (x : Course) (a : Position) (s : Moment)
    (early : s.through x.back.time = true) :
    Initiative.start x (motion a x.back s) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have e := ((Initiative.start_iff ..).mp h).2.2.1
  change x.back.time.earlier s = true at e
  rw [Moment.before_iff] at e
  rw [Moment.through_iff] at early
  omega

end Dogma.Guarantee.Main.AfterBurden
