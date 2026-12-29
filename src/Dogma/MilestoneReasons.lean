import Dogma.MilestoneTrials


set_option autoImplicit false
namespace Dogma.Mercy.Milestones
open Notice (Sheet Accounting)
inductive State where
  | inspect | different | blocked | waiting | expired | fulfilled (t : Moment)
  deriving DecidableEq, Repr

def status (f : Book) (c : Moment) :=
  match account f c with
  | none => State.inspect
  | some (some t,_) => .fulfilled t
  | some (none,_) =>
    if f.proposed≠f.accepted then .different
    else if agrees .contract f.proposed.agreement f.proposed.original c f.rights then
      if f.proposed.deadline.through c then .expired else .waiting
    else .blocked

def Reason (f : Book) (c : Moment) : State → Prop
  | .inspect => ¬Valid f c
  | .fulfilled t => Valid f c ∧ First f c t
  | .different => Valid f c ∧ f.proposed≠f.accepted
  | .blocked => Valid f c ∧ f.proposed=f.accepted ∧ ¬Signed f c
  | .waiting => Valid f c ∧ Signed f c ∧ (¬∃ t,First f c t) ∧
      f.proposed.deadline.through c=false
  | .expired => Valid f c ∧ Signed f c ∧ (¬∃ t,First f c t) ∧
      f.proposed.deadline.through c=true

theorem reason (f c s) : status f c=s ↔ Reason f c s := by
  cases e : account f c with
  | none =>
    have k := (unknown ..).mp e
    cases s <;> simp [status,e,Reason,k]
  | some y =>
    obtain ⟨o,z⟩ := y
    cases o with
    | some t =>
      obtain ⟨v,h,_⟩ := (granted ..).mp e
      have u : ∀ r, First f c r ↔ t=r := by
        intro r
        exact ⟨unique _ _ _ _ v h,by rintro rfl;exact h⟩
      have a := h.1
      have b := h.1.1
      cases s <;> simp [status,e,Reason,v,a,b,u]
    | none =>
      obtain ⟨v,h,_⟩ := (pending ..).mp e
      have k : ∀ t, ¬First f c t := fun t x => h ⟨t,x⟩
      cases a : decide (f.proposed=f.accepted) with
      | false =>
        have b := of_decide_eq_false a
        have d : ¬ Signed f c := fun x => b x.1
        cases s <;> simp [status,e,Reason,v,b,k,d]
      | true =>
        have b := of_decide_eq_true a
        have d : Signed f c ↔ agrees .contract f.proposed.agreement
            f.proposed.original c f.rights=true := by rw [agreement];exact and_iff_right b
        cases u : agrees .contract f.proposed.agreement f.proposed.original c f.rights <;>
          cases w : f.proposed.deadline.through c <;> cases s <;>
            simp [status,e,Reason,v,← b,k,d,u,w]

open Tests in
theorem paths :
    status {agreed with complete:=.unknown} cut=.inspect ∧
    status {agreed with accepted:={agreed.accepted with threshold:=41}} cut=.different ∧
    status {agreed with rights:=[outsider]} cut=.blocked ∧
    status agreed ⟨5,1⟩=.waiting ∧ status agreed ⟨5,2⟩=.fulfilled ⟨5,2⟩ ∧
    status (input [coin 40 4]) ⟨5,3⟩=.expired ∧
    status (input [coin 40 4]) cut=.expired := by decide
end Dogma.Mercy.Milestones
