import Dogma.GuaranteeRelay





set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Guarantee.Revision.Pact
open Redraft

variable {α β : Type}



structure Offer (E α : Type) where
  source : Undertaking
  original : Key
  changed : E
  revision : Key
  before : α
  after : α
  deriving DecidableEq

structure Signed (E α : Type) where
  paper : Offer E α
  signer : Person
  addressee : Person
  received : Moment
  accepts : Bool
  issuerAgrees : Bool



inductive RecordKind where
  | complete
  | partialList
  | conflict
  deriving DecidableEq, Repr

structure Record (E α : Type) where
  assent : List (Signed E α)
  inventory : RecordKind

variable {E : Type} [DecidableEq E] [DecidableEq α]

def yes (p : Offer E α) (t cut : Moment) (s : Signed E α) : Bool :=
  decide (s.paper=p) && p.original != p.revision && s.signer==p.source.parties.principal &&
  s.addressee==p.source.parties.guarantor && t.earlier s.received &&
  s.received.through cut && s.accepts && s.issuerAgrees

def Valid (p : Offer E α) (t cut : Moment) (s : Signed E α) : Prop :=
  s.paper=p ∧ p.original ≠ p.revision ∧ s.signer=p.source.parties.principal ∧
  s.addressee=p.source.parties.guarantor ∧ t.earlier s.received=true ∧
  s.received.through cut=true ∧ s.accepts=true ∧ s.issuerAgrees=true

theorem yes_iff (p : Offer E α) t cut s :
    yes p t cut s=true ↔ Valid p t cut s := by
  simp [yes,Valid,and_assoc]

def Changed (p : Offer E α) (t cut : Moment) (r : Record E α) : Prop :=
  ∃ s ∈ r.assent, Valid p t cut s

theorem found_iff (p : Offer E α) t cut r :
    r.assent.any (yes p t cut)=true ↔ Changed p t cut r := by
  simp [List.any_eq_true,yes_iff,Changed]




def choose (p : Offer E α) (t cut : Moment) (v : Reach) (via : Delivery)
    (r : Record E α) : Option α :=
  if r.inventory==.conflict then none
  else if r.assent.any (yes p t cut) then some p.after
  else if r.inventory==.complete && shield v via then some p.before else none

theorem choose_iff (p : Offer E α) t cut v via r z :
    choose p t cut v via r=some z ↔
    r.inventory≠.conflict ∧ ((Changed p t cut r ∧ z=p.after) ∨
      (¬ Changed p t cut r ∧ r.inventory=.complete ∧ shield v via=true ∧ z=p.before)) := by
  rw [← found_iff]
  unfold choose
  cases h : r.inventory <;> cases g : r.assent.any (yes p t cut) <;>
    cases j : shield v via <;> simp [h,g,j] <;> exact eq_comm

theorem onlySigned (p : Offer E α) t cut v via r z
    (h : choose p t cut v via r=some z) (d : z≠p.before) :
    z=p.after ∧ ∃ s ∈ r.assent, Valid p t cut s := by
  rcases ((choose_iff ..).mp h).2 with ⟨j,k⟩|⟨_,_,_,k⟩
  · exact ⟨k,j⟩
  exact False.elim (d k)


theorem unapproved (p : Offer E α) (t cut v via r)
    (h : r.inventory=.complete) (s : shield v via=true) (a : ¬ Changed p t cut r) :
    choose p t cut v via r=some p.before := by
  exact (choose_iff ..).mpr ⟨by simp [h],Or.inr ⟨a,h,s,rfl⟩⟩

theorem unknown (p : Offer E α) (t cut v via r)
    (h : r.inventory=.partialList) (a : ¬ Changed p t cut r) :
    choose p t cut v via r=none := by
  have k := Bool.eq_false_iff.mpr (mt (found_iff ..).mp a)
  simp [choose,h,k]

theorem compare (p : Offer E α) {F : Type} [DecidableEq F] (q : Offer F α)
    (t t' cut cut' v v' via via' r r') (read : α → β) (same : p.before=q.before)
    (h : r.inventory=.complete) (s : shield v via=true) (a : ¬ Changed p t cut r)
    (h' : r'.inventory=.complete) (s' : shield v' via'=true) (a' : ¬ Changed q t' cut' r') :
    (choose p t cut v via r).map read = (choose q t' cut' v' via' r').map read := by
  rw [unapproved _ _ _ _ _ _ h s a,unapproved _ _ _ _ _ _ h' s' a',same]

end Dogma.Guarantee.Revision.Pact
