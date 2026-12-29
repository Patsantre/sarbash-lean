import Dogma.GardenVisit


set_option autoImplicit false
namespace Dogma.Foreign.Tenants
open Actor
structure Housing where
  sublet : Dwelling
  dwelling : Key
  debt : Bond
  longArrears : Moment
  ends : Option Moment
  deriving Repr, DecidableEq

def active (h : Housing) (t : Tender) :=
  h.debt==t.frame.principal && h.sublet.house==h.dwelling && wantsToKeep h.sublet t &&
    t.frame.intact && !t.frame.assigned && t.overdue && t.due.earlier h.longArrears &&
    h.longArrears.through t.frame.proposal.time && h.ends.all t.frame.proposal.time.earlier

def avoided (h : Housing) (t : Tender) (accepted causal : Bool) :=
  active h t && taken t accepted && !t.elsewhereDefective && inFull t && causal

theorem risk (h t accepted causal) : avoided h t accepted causal=true ↔
    h.debt=t.frame.principal ∧ h.sublet.house=h.dwelling ∧
    h.sublet.rental=t.frame.principal.deal ∧ h.sublet.claim=t.frame.principal.key ∧
    h.sublet.tenant=t.frame.principal.debtor ∧ h.sublet.occupant=t.frame.proposal.what.giver ∧
    h.sublet.landlord=t.frame.principal.creditor ∧ h.sublet.continuedUse=true ∧
    h.sublet.exposedByCancellation=true ∧ t.frame.intact=true ∧ ¬Commissioned t.frame ∧
    Arrears t ∧ t.due.earlier h.longArrears=true ∧
    h.longArrears.through t.frame.proposal.time=true ∧
    (∀ d, h.ends=some d → t.frame.proposal.time.earlier d=true) ∧
    Outsider t.frame ∧ Same t.frame ∧ accepted=true ∧ t.elsewhereDefective=false ∧
    t.frame.proposal.what.units=t.frame.principal.units ∧ causal=true := by
  cases e : h.ends <;>
    simp [avoided,active,wantsToKeep,e,receipt_iff,arrears_iff,←assigned_iff,inFull,
      and_assoc]

theorem three (t) (p : Proper t) (q : ¬Commissioned t.frame)
    (k : Arrears t ∨ (∃ h∈t.threats, Danger t.frame h) ∨
      ∃ a∈t.assistance, Gesture t.frame a) :
    must .examples t=true := by
  apply (required_iff ..).mpr
  refine ⟨p,?_⟩
  rcases k with m|m|m
  · exact ⟨.overdue,q,m⟩
  · exact ⟨.loss,q,m⟩
  · exact ⟨.management,q,rfl,m⟩

theorem danger (v t) (p : Proper t) (q : ¬Commissioned t.frame)
    (k : ∃ h∈t.threats, Danger t.frame h) :
    must v t=true ∧ Reason.loss ∈ grounds v t :=
  ⟨(required_iff ..).mpr ⟨p,.loss,q,k⟩,(grounds_iff ..).mpr ⟨q,k⟩⟩

def flat : Housing := ⟨⟨10,30,8,17,7,20,true,true⟩,8,sublease.frame.principal,⟨9,0⟩,none⟩
def apart := {sublease with frame:=forDebtor (.money 1) 30 9 70}

theorem rent :
    must .listed sublease=true ∧ grounds .examples sublease=[.overdue] ∧
    avoided flat sublease true true=true ∧
    avoided {flat with dwelling:=9} sublease true true=false ∧
    avoided {flat with ends:=some ⟨9,1⟩} sublease true true=false ∧
    avoided {flat with ends:=some ⟨9,2⟩} sublease true true=true ∧
    avoided {flat with longArrears:=⟨9,2⟩} sublease true true=false ∧
    avoided flat sublease true false=false ∧ avoided flat sublease false true=false ∧
    avoided flat apart true true=false ∧ (residual apart true).openAmount=30 := by
  repeat' first | apply And.intro | rfl

def hazard (l : Lease) (s : EndPoint) (x : Moment) :=
  let f := securedPayment x.day
  let r := {f.frame with proposal:={f.frame.proposal with time:=x}}
  let t := {f with frame:=r,threats:=[leaseRisk l r s]}
  (grounds .listed t,must .listed t,prevented l t s true true)

theorem asset :
    hazard lease .enforced ⟨6,0⟩=([.overdue],true,false) ∧
    hazard lease .enforced ⟨6,1⟩=([.overdue,.loss],true,true) ∧
    hazard lease .rightArises ⟨6,1⟩=([.overdue],true,false) ∧
    hazard lease .enforced ⟨7,1⟩=([.overdue,.loss],true,true) ∧
    hazard lease .enforced ⟨7,2⟩=([.overdue],true,false) ∧
    hazard {lease with target:=8} .enforced ⟨7,1⟩=([.overdue],true,false) ∧
    hazard {lease with securedDeal:=18} .enforced ⟨7,1⟩=([.overdue],true,false) ∧
    hazard {lease with consent:=true} .enforced ⟨7,1⟩=([.overdue],true,false) := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.Tenants
