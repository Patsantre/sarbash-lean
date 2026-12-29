import Dogma.Neighbour



set_option autoImplicit false
namespace Dogma.Foreign
open Actor

inductive EndPoint where | rightArises | enforced
  deriving DecidableEq, Repr
structure Lease where
  landlord : Person
  lessee : Person
  pledgee : Person
  asset : Key
  target : Key
  secured : Key
  securedDeal : Deal
  charged : Moment
  letAt : Moment
  consent : Bool
  defaultAt : Moment
  rightAt : Moment
  foreclosure : Moment
  deriving DecidableEq, Repr

def endpoint (s : EndPoint) (l : Lease) :=
  match s with | .rightArises => l.rightAt | .enforced => l.foreclosure

def setup (l : Lease) (r : Frame) :=
  l.landlord == r.principal.debtor && l.lessee == r.proposal.what.giver &&
  l.pledgee == r.principal.creditor && l.secured == r.principal.key && l.target == l.asset && l.securedDeal == r.principal.deal &&
  l.charged.earlier l.letAt && !l.consent && l.letAt.through l.defaultAt &&
  l.defaultAt.through l.rightAt && l.rightAt.earlier l.foreclosure

def LiveRisk (l : Lease) (r : Frame) (s : EndPoint) :=
  l.landlord = r.principal.debtor ∧ l.lessee = r.proposal.what.giver ∧
  l.pledgee = r.principal.creditor ∧ l.secured = r.principal.key ∧ l.target = l.asset ∧ l.securedDeal = r.principal.deal ∧
  l.charged.earlier l.letAt = true ∧ l.consent = false ∧ l.letAt.through l.defaultAt = true ∧
  l.defaultAt.through l.rightAt = true ∧ l.rightAt.earlier l.foreclosure = true ∧
  l.rightAt.through r.proposal.time = true ∧ r.proposal.time.earlier (endpoint s l) = true

def leased (l : Lease) (r : Frame) (s : EndPoint) :=
  setup l r && l.rightAt.through r.proposal.time && r.proposal.time.earlier (endpoint s l)

theorem leased_iff (l : Lease) (r : Frame) (s : EndPoint) :
    leased l r s = true ↔ LiveRisk l r s := by
  simp [leased,setup,LiveRisk,and_assoc]

theorem premature (l : Lease) (r : Frame) :
    leased l r .rightArises = false := by
  have h : ¬ LiveRisk l r .rightArises := by
    intro v
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lo,hi⟩ := v
    simp only [Moment.through_iff,Moment.before_iff,endpoint] at lo hi
    omega
  rw [← leased_iff] at h
  simpa using h

def leaseRisk (l : Lease) (r : Frame) (s : EndPoint) : Threat :=
  ⟨l.lessee,l.landlord,l.secured,l.asset,l.target,leased l r s,true,r.principal,r.proposal⟩

theorem source (l : Lease) (r : Frame) (s : EndPoint) :
    imminent r (leaseRisk l r s) = true ↔ LiveRisk l r s := by
  rw [danger_iff]
  simp only [Danger,leaseRisk,leased_iff]
  exact ⟨fun h => h.2.2.2.2.1,fun h => ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.2.2.1.symm,h,True.intro,True.intro,True.intro⟩⟩

def prevented (l : Lease) (t : Tender) (s : EndPoint) (accepted causal : Bool) :=
  leased l t.frame s && taken t accepted && inFull t && causal

theorem avoids_iff (l : Lease) (t : Tender) (s : EndPoint) (accepted causal : Bool) :
    prevented l t s accepted causal = true ↔ LiveRisk l t.frame s ∧
      Outsider t.frame ∧ Same t.frame ∧ accepted = true ∧
        t.frame.proposal.what.units = t.frame.principal.units ∧ causal = true := by
  simp [prevented,leased_iff,receipt_iff,inFull,and_assoc]

def lease : Lease :=
  ⟨10,30,20,9,9,7,17,⟨1,2⟩,⟨2,2⟩,false,⟨5,0⟩,⟨6,1⟩,⟨7,2⟩⟩
def lessee (v : EndPoint) : Tender :=
  let r := forDebtor (.thing 2) 30 7 100
  {frame:=r,due:=⟨4,9⟩,threats:=[leaseRisk lease r v]}

def securedPayment (day : Nat) : Tender := {sale day with due:=⟨4,9⟩}

theorem sameSecurity (l r s) (h : imminent r (leaseRisk l r s)=true) :
    l.secured=r.principal.key ∧ l.securedDeal=r.principal.deal := by
  have k := (source ..).mp h
  exact ⟨k.2.2.2.1,k.2.2.2.2.2.1⟩

def newDeal (l : Lease) :=
  let t := lessee .enforced
  let r := {t.frame with
    principal:={t.frame.principal with deal:=18}
    proposal:={t.frame.proposal with deal:=18}}
  {t with frame:=r,threats:=[leaseRisk l r .enforced]}

theorem financed :
    must .listed (newDeal lease)=false ∧
    prevented lease (newDeal lease) .enforced true true=false ∧
    must .listed (newDeal {lease with securedDeal:=18})=true ∧
    prevented {lease with securedDeal:=18} (newDeal {lease with securedDeal:=18})
      .enforced true true=true := by decide

theorem riskWindow :
    must .listed (lessee .enforced) = true ∧
    must .listed (lessee .rightArises) = false ∧
    prevented lease (securedPayment 7) .enforced true true = true ∧
    prevented lease (securedPayment 7) .rightArises true true = false ∧
    prevented lease (securedPayment 7) .enforced false true = false ∧
    prevented lease (securedPayment 7) .enforced true false = false ∧
    prevented lease (securedPayment 8) .enforced true true = false ∧
    prevented {lease with consent:=true} (securedPayment 7) .enforced true true = false := by decide



theorem same_duty :
    let payment := {sale 7 with due:=⟨4,9⟩}
    must .listed {payment with threats:=[leaseRisk lease payment.frame .rightArises]} = true ∧
    must .listed {payment with threats:=[leaseRisk lease payment.frame .enforced]} = true ∧
    prevented lease payment .rightArises true true = false ∧
    prevented lease payment .enforced true true = true := by decide

structure Dwelling where
  tenant : Person
  occupant : Person
  house : Key
  rental : Deal
  claim : Key
  landlord : Person
  continuedUse : Bool
  exposedByCancellation : Bool
  deriving DecidableEq, Repr

def wantsToKeep (d : Dwelling) (t : Tender) :=
  d.rental == t.frame.principal.deal && d.claim == t.frame.principal.key &&
    d.tenant == t.frame.principal.debtor && d.occupant == t.frame.proposal.what.giver &&
    d.landlord == t.frame.principal.creditor && d.continuedUse && d.exposedByCancellation

theorem housing :
    wantsToKeep ⟨10,30,8,17,7,20,true,true⟩ sublease = true ∧
    wantsToKeep ⟨10,31,8,17,7,20,true,true⟩ sublease = false ∧
    grounds .listed sublease = [.overdue] ∧
    grounds .listed (sale 8) = [] := by decide
end Dogma.Foreign
