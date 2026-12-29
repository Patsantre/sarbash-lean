import Dogma.Possession
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Foreign.Timed
open Actor

theorem byOrder (v) (t : Tender) (h : Reason.order ∈ grounds v t) :
    Trace.Admissible (opened t.frame) ∧
    ∃ x ∈ t.frame.directions, Instruction t.frame.principal t.frame.proposal x ∧
      x.uid≠t.frame.proposal.uid ∧ x.time.earlier t.frame.proposal.time=true := by
  have g : Commissioned t.frame := (grounds_iff ..).mp h
  exact visibleOrder t.frame g

theorem payable (v) (t : Tender) (b paid n m) (h : pairBalances t.frame b paid=some (n,m))
    (p : Proper t) : must v t=true ∧ Reason.order ∈ grounds v t := by
  have q := outward _ _ ((pair_iff ..).mp h).1
  exact ⟨(required_iff ..).mpr ⟨p,.intro .order q⟩,(grounds_iff ..).mpr q⟩

theorem ownProposal (v) (t : Tender) (h : Reason.loss ∈ grounds v t) :
    ∃ x ∈ t.threats, x.obligation=t.frame.principal ∧ x.offer=t.frame.proposal ∧
      x.holder=t.frame.proposal.what.giver ∧ x.owner=t.frame.principal.debtor := by
  have g : ¬Commissioned t.frame ∧ ∃ h ∈ t.threats, Danger t.frame h := (grounds_iff ..).mp h
  obtain ⟨_,x,m,y,z,_,_,_,_,p,q⟩ := g
  exact ⟨x,m,p,q,y,z⟩

def test (xs : List (Item Order)) : Tender := {frame:={factory with directions:=xs},due:=⟨5,0⟩}
def both (xs : List (Item Order)) :=
  let t := test xs
  (must .listed t,taken t true,pairBalances t.frame supplier true)
theorem collision :
    let a := instruction true false
    let k := {a with uid:=7,time:=⟨4,3⟩}
    both [a]=(true,true,some (0,0)) ∧
    both [{a with uid:=8,time:=⟨5,1⟩}]=(false,true,none) ∧
    both [{a with uid:=8}]=(false,true,none) ∧
    both [{a with time:=⟨5,1⟩}]=(false,true,none) ∧
    both [{a with time:=⟨5,0⟩}]=(true,true,some (0,0)) ∧
    both [a,a]=(false,true,none) ∧
    both [k,a]=(false,true,none) ∧
    both [a,{k with what:={k.what with internalKey:=10}}]=(true,true,none) ∧
    both [a,k]=(true,true,some (0,0)) := by
  intro a k; repeat' first | apply And.intro | rfl

def move (t : Tender) (m : Moment) :=
  {t with frame:={t.frame with proposal:={t.frame.proposal with time:=m}}}
def latest := move (lessee .enforced) ⟨7,2⟩
def cash :=
  let t := securedPayment 7
  {t with threats:=[leaseRisk lease t.frame .enforced]}
theorem tenant :
    grounds .listed (lessee .enforced)=[.loss] ∧
    leased lease latest.frame .enforced=false ∧
    grounds .listed latest=[] ∧ must .listed latest=false ∧
    must .listed {latest with threats:=[leaseRisk lease latest.frame .enforced]}=false ∧
    grounds .listed (move (lessee .enforced) ⟨6,1⟩)=[] ∧
    grounds .listed cash=[.overdue,.loss] ∧
    grounds .listed (move cash ⟨7,2⟩)=[.overdue] ∧
    must .listed (move cash ⟨7,2⟩)=true ∧
    imminent {cash.frame with principal:={cash.frame.principal with deal:=18}}
      (leaseRisk lease cash.frame .enforced)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.Timed
