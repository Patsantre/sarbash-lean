import Dogma.PrincipalPactFile





set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Pact.Rider
open Reserved
variable {α : Type}

structure Packet (α : Type) where
  file : Docket
  reading : FormReading
  old : Nat
  facts : List Key
  answer : Answer
  proposal : Offer Initiative α
  proof : Record Initiative α

def passes (q : Packet α) (t : Moment) : Bool :=
  let p := q.proposal.changed
  q.proposal.source==q.file.origin.text && p.change != Edit.cancel &&
    q.file.rules.all (fun r => r.withAssent) &&
    check q.reading q.file p q.old q.facts [q.answer] t

def Admitted (q : Packet α) (t : Moment) : Prop :=
  let p := q.proposal.changed
  q.proposal.source=q.file.origin.text ∧ p.change≠Edit.cancel ∧
    (∀ r ∈ q.file.rules, r.withAssent=true) ∧ certified q.file p q.old t=true ∧
    p.arrived.through t=true ∧
    ∃ r ∈ q.file.rules, covers q.old r.scope p.change=true ∧ shape q.reading p r=true ∧
      (∀ k, r.condition=some k → k∈q.facts) ∧ valid p t q.answer=true

theorem passes_iff (q : Packet α) t : passes q t=true ↔ Admitted q t := by
  simp only [passes,Admitted,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,check_iff,and_assoc]
  constructor
  · rintro ⟨e,d,h,c,b,r,u,s,a,y,m⟩
    refine ⟨e,d,h,c,b,r,u,s,a,y,?_⟩
    have p := h r u
    simpa [p] using m
  rintro ⟨e,d,h,c,b,r,u,s,a,y,m⟩
  exact ⟨e,d,h,c,b,r,u,s,a,y,Or.inr ⟨q.answer,by simp,m⟩⟩

variable [DecidableEq α]
def inside (q : Packet α) (t : Moment) :=
  if passes q t then
    choose q.proposal q.answer.letter.received t .purpose .directly q.proof
  else none

theorem result_iff (q : Packet α) t z :
    inside q t=some z ↔ Admitted q t ∧ q.proof.inventory≠.conflict ∧
    ((Changed q.proposal q.answer.letter.received t q.proof ∧ z=q.proposal.after) ∨
      (¬ Changed q.proposal q.answer.letter.received t q.proof ∧
        q.proof.inventory=.complete ∧ z=q.proposal.before)) := by
  unfold inside
  split <;> simp_all [passes_iff,choose_iff,shield]

theorem intact (q : Packet α) t (h : Admitted q t)
    (p : q.proof.inventory=.complete)
    (n : ¬ Changed q.proposal q.answer.letter.received t q.proof) :
    inside q t=some q.proposal.before := by
  exact (result_iff ..).mpr ⟨h,by simp [p],Or.inr ⟨n,p,rfl⟩⟩

end Dogma.Guarantee.Revision.Pact.Rider
