import Dogma.TenderTime
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Foreign.Commission
open Actor

structure Result where
  against : Person
  required : Bool
  remains : Nat
  internalLeft : Nat
  deriving Repr, DecidableEq

def ordinary (t : Tender) (b : Bond) :=
  t.frame.principal.debtor != t.frame.principal.creditor &&
    b.deal != t.frame.principal.deal && t.frame.principal.basis==.agreement &&
    b.basis==.agreement && !t.elsewhereDefective && t.selectPerson.isEmpty && inFull t

def examine (v : Reading) (t : Tender) (b : Bond) (received : Bool) :=
  if ordinary t b then
    (pairBalances t.frame b received).map fun m =>
      Result.mk t.frame.principal.answer.against (must v t) m.1 m.2
  else none

theorem assigned (v t) (h : Commissioned t.frame) :
    must v t=true ↔ Proper t :=
  ⟨fun a => ((required_iff ..).mp a).1,fun a => (required_iff ..).mpr ⟨a,.order,h⟩⟩

theorem obligations (v t b received z) (ok : examine v t b received=some z) :
    Triangle t.frame b ∧ z.against=t.frame.principal.debtor ∧
    z.against≠t.frame.proposal.what.giver ∧ z.required=true ∧
    z.remains+(if received then t.frame.proposal.what.units else 0)=t.frame.principal.units ∧
    z.internalLeft+(if received then t.frame.proposal.what.units else 0)=b.units := by
  unfold examine at ok
  split at ok
  · next h =>
    simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true',
      inFull,beq_iff_eq,and_assoc] at h
    obtain ⟨_,_,_,_,valid,free,full⟩ := h
    have named : t.selectPerson=[] := by cases e : t.selectPerson <;> simp [e,List.isEmpty] at free ⊢
    obtain ⟨⟨n,m⟩,pair,rfl⟩ := Option.map_eq_some'.mp ok
    obtain ⟨u,_,w,y⟩ := (pair_iff ..).mp pair
    have proper : Proper t := ⟨u.1,u.2.1,valid,named,.inl full⟩
    exact ⟨u,rfl,no_new_debtor _ ((remote_iff ..).mpr u.1),
      (Timed.payable v t b received n m pair proper).1,w,y⟩
  · contradiction

def terms (r : Frame) : Tender := {frame:=r,due:=⟨6,0⟩}
def route (r : Frame) (b : Bond) (received : Bool) :=
  examine .listed (terms r) b received

theorem instruct :
    route (bank false) buyer true=none ∧
    must .listed (terms (bank false))=false ∧
    route (bank true) buyer false=some ⟨10,true,100,100⟩ ∧
    route (bank true) buyer true=some ⟨10,true,0,0⟩ ∧
    route (bank true) {buyer with units:=120} true=some ⟨10,true,0,20⟩ ∧
    route (bank true) {buyer with debtor:=31} true=none ∧
    route (bank true) {buyer with units:=99} true=none ∧
    must .listed {terms (bank true) with selectPerson:=[.contract]}=false ∧
    must .listed {terms factory with elsewhereDefective:=true}=false ∧
    must .listed (terms factory)=true ∧
    must .examples {terms factory with frame:={factory with jobs:=[staff]}}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.Commission
