import Dogma.DepositNeutral
import Dogma.DepositPossibility
import Dogma.Positions




set_option autoImplicit false
namespace Dogma.Position

inductive Attribution where
  | certain | pendingEstate | dispute
  deriving Repr, DecidableEq


def visibleTo (s : Attribution) (b : Bond) : Option Person :=
  if s == .certain then some b.creditor else none

theorem invisible (s b) : visibleTo s b = none ↔
    (s = .pendingEstate ∨ s = .dispute) ∧
    ∃ k d, Owes b d k b.conduct b.object b.units := by
  obtain ⟨k,d,w,_⟩ := two_roles b
  have a : ∃ k d, Owes b d k b.conduct b.object b.units := ⟨k,d,w⟩
  cases s <;> simp [visibleTo,a]

end Dogma.Position

namespace Dogma.Deposit.Rivals

structure Record where
  visit : Visit
  other : Person
  clear : Bool
  prevents : Bool
  ready : Bool
  paper : Option Key
  office : Office
  deriving Repr, DecidableEq

def first (x : Record) := x.visit.claim.claim.creditor



def scenario (x : Record) (p q : Person) : File :=
  let b := x.visit.claim.claim
  let v := {x.visit with claim := {x.visit.claim with claim := {b with creditor:=p}}}
  {context:={visit:=v, issue:=.rivals q, evident:=x.clear, ready:=x.ready, prevents:=(if x.prevents then [.dispute] else [])}
   security:=x.paper
   office:=x.office
   pact:=none}

def a (x : Record) := scenario x (first x) x.other
def b (x : Record) := scenario x x.other (first x)

def allowed (x : Record) := byLaw (a x) && byLaw (b x)

theorem single (x p q) :
    byLaw (scenario x p q) = true ↔
    Base (scenario x p q) ∧ Available (scenario x p q).subject x.office.kind
      x.office.authorizedCourt ∧
    x.ready = true ∧ x.prevents = true ∧ x.clear = true ∧ p ≠ q := by
  rw [byLaw_iff]
  cases h : x.prevents <;>
    simp [Statutory,Reason,Apparent,scenario,h,ne_comm (a:=q),and_assoc]

theorem both (x) : allowed x = true ↔
    Base (a x) ∧ Base (b x) ∧ Available (a x).subject x.office.kind
      x.office.authorizedCourt ∧ x.ready = true ∧ x.prevents = true ∧
        x.clear = true ∧ first x ≠ x.other := by
  have s : (b x).subject = (a x).subject := rfl
  simp only [allowed,Bool.and_eq_true,a,b,single]
  unfold a b at s
  rw [s,ne_comm (a:=x.other)]
  exact ⟨fun ⟨⟨c,d,h⟩,e,_⟩ => ⟨c,e,d,h⟩,fun ⟨c,e,d,h⟩ => ⟨⟨c,d,h⟩,e,d,h⟩⟩

theorem permission (x) (h : allowed x = true) :
    (∃ d, Effective (a x) d (a x).date) ∧
    (∃ e, Effective (b x) e (b x).date) ∧
    Possibility.held (a x) none = 0 ∧ Possibility.held (b x) none = 0 := by
  obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨(Possibility.possible_iff _).mp (by simp [access,i]),
    (Possibility.possible_iff _).mp (by simp [access,j]),rfl,rfl⟩

theorem cannotName (x d t) (h : allowed x = true) :
    ¬ (Effective (a x) d t ∧ Effective (b x) d t) := by
  rintro ⟨l,r⟩
  exact ((both x).mp h).2.2.2.2.2.2 (l.2.1.2.1.symm.trans r.2.1.2.1)



theorem sameReceipt (x) (h : allowed x = true) :
    ∃ d e, Effective (a x) d (a x).date ∧ Effective (b x) e (b x).date ∧
      d.receipt = e.receipt ∧ d.forWhom ≠ e.forWhom ∧
      d.receipt.what.units = x.visit.claim.claim.units := by
  obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨Trials.tender _,Trials.tender _,
    (Possibility.sample _ (by simp [access,i])).1,(Possibility.sample _ (by simp [access,j])).1,
    rfl,((both x).mp h).2.2.2.2.2.2,rfl⟩

end Dogma.Deposit.Rivals
