import Dogma.PrincipalPact
import Dogma.GuaranteeReservedFile



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Guarantee.Revision.Pact
open Redraft
variable {α β : Type}

structure File (α : Type) where
  trail : Relay.File
  old : Nat
  evidence : List Key
  confirmation : Endorsement
  internal : Offer Amendment α
  record : Record Amendment α

def date (x : File α) := x.confirmation.notice.received
def outside (x : File α) (cut : Moment) : Option Edition :=
  let a := x.internal.changed
  if x.internal.source==x.trail.d.text && Relay.delivered x.trail a.offer.delivered &&
      priorCut x.trail.d.text cut cut then
    replacement (Relay.edition x.trail) a x.old x.evidence [x.confirmation] cut .receipt
  else none

def Applied (x : File α) (cut : Moment) (z : Edition) : Prop :=
  let a := x.internal.changed
  let v := Relay.edition x.trail
  x.internal.source=x.trail.d.text ∧ Relay.delivered x.trail a.offer.delivered=true ∧
  priorCut x.trail.d.text cut cut=true ∧
  ∃ n, Ready v a x.old n x.evidence [x.confirmation] cut .receipt ∧
    z=⟨a.next,changeSum v.content n,v.right⟩

theorem outside_iff (x : File α) cut z :
    outside x cut=some z ↔ Applied x cut z := by
  unfold outside
  dsimp only
  split <;> simp_all [Applied,replace_iff,and_assoc]

variable [DecidableEq α]

def run (x : File α) (cut : Moment) (v : Reach) :=
  (outside x cut).map fun z =>
    (z,choose x.internal (date x) cut v (Relay.path x.trail) x.record)

theorem run_iff (x : File α) cut v z i :
    run x cut v=some (z,some i) ↔
    Applied x cut z ∧ x.record.inventory≠.conflict ∧
    ((Changed x.internal (date x) cut x.record ∧ i=x.internal.after) ∨
    (¬ Changed x.internal (date x) cut x.record ∧ x.record.inventory=.complete ∧
      shield v (Relay.path x.trail)=true ∧ i=x.internal.before)) := by
  simp [run,Option.map_eq_some,outside_iff,choose_iff,and_assoc]
  exact ⟨fun ⟨_,h,e,k⟩ => ⟨e ▸ h,k⟩,fun ⟨h,k⟩ => ⟨_,h,rfl,k⟩⟩

theorem without (x : File α) cut v z (a : Applied x cut z)
    (h : x.record.inventory=.complete) (s : shield v (Relay.path x.trail)=true)
    (n : ¬ Changed x.internal (date x) cut x.record) :
    run x cut v=some (z,some x.internal.before) := by
  exact (run_iff ..).mpr ⟨a,by simp [h],Or.inr ⟨n,h,s,rfl⟩⟩

theorem necessary (x : File α) cut v z i (h : run x cut v=some (z,some i))
    (d : i≠x.internal.before) :
    Applied x cut z ∧ i=x.internal.after ∧
    ∃ a ∈ x.record.assent, a.paper=x.internal ∧ a.signer=x.trail.d.text.parties.principal ∧
      a.addressee=x.trail.d.text.parties.guarantor ∧ (date x).earlier a.received=true ∧
      a.received.through cut=true ∧ a.accepts=true ∧ a.issuerAgrees=true := by
  obtain ⟨applied,_,u⟩ := (run_iff ..).mp h
  rcases u with ⟨⟨a,e,doc,_,who,to,after,known,yes,both⟩,q⟩ | ⟨_,_,_,bad⟩
  · rw [applied.1] at who to
    exact ⟨applied,q,a,e,doc,who,to,after,known,yes,both⟩
  exact (d bad).elim



def view (f : α → β) (x : File α) (cut v) :=
  (run x cut v).bind fun pair => pair.2.map f

theorem holds (f : α → β) (x : File α) cut v z (a : Applied x cut z)
    (h : x.record.inventory=.complete) (s : shield v (Relay.path x.trail)=true)
    (n : ¬ Changed x.internal (date x) cut x.record) :
    view f x cut v=some (f x.internal.before) := by
  unfold view
  rw [without x cut v z a h s n]
  rfl


theorem invariance (f : α → β) (x y : File α) cut v z w
    (a : Applied x cut z) (a' : Applied y cut w)
    (h : x.record.inventory=.complete) (s : shield v (Relay.path x.trail)=true)
    (n : ¬ Changed x.internal (date x) cut x.record)
    (h' : y.record.inventory=.complete) (s' : shield v (Relay.path y.trail)=true)
    (n' : ¬ Changed y.internal (date y) cut y.record)
    (same : x.internal.before=y.internal.before) :
    view f x cut v=view f y cut v := by
  rw [holds _ _ _ _ _ a h s n,holds _ _ _ _ _ a' h' s' n',same]

end Dogma.Guarantee.Revision.Pact
