import Dogma.AccidentalRecovery
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Gain.Accident.Entries
open One.GainReturn.Movement




def laterSteps (x : Return) := x.accepted ++ [x.offer]
def keys (u : Bank) (x : Return) :=
  u.proposal.uid :: u.posting.debit.wire.uid :: (laterSteps x).map Item.uid

inductive Result where
  | clash (original : Bond)
  | posted (original : Bond) (answer : Decision)
  deriving DecidableEq,Repr

def inspect (f : File) (x : Return) : Option Result :=
  match f.episode with
  | .mixed _ => none
  | .paidBy u => (title f).map fun b =>
    if EventKeys.distinct (keys u x) then .posted b (investigate u.posting f.debts x)
    else .clash b

theorem collision (f x u b) (e : f.episode=.paidBy u) :
    inspect f x=some (.clash b) ↔ Owed f b ∧ ¬ EventKeys.Unique (keys u x) := by
  rw [← title_iff,← EventKeys.distinct_iff]
  cases w : EventKeys.distinct (keys u x) <;> simp [inspect,e,w]

theorem examined (f x u b a r) (e : f.episode=.paidBy u) :
    inspect f x=some (.posted b (.reply (.examined b a r))) ↔
      Owed f b ∧ EventKeys.Unique (keys u x) ∧
      assessed u.posting (some 0) x=some (.examined b a r) := by
  have h : inspect f x=some (.posted b (.reply (.examined b a r))) ↔
      title f=some b ∧ EventKeys.distinct (keys u x)=true ∧
      investigate u.posting f.debts x=.reply (.examined b a r) := by
    cases w : EventKeys.distinct (keys u x) <;> simp [inspect,e,w]
    constructor
    · rintro ⟨_,y,rfl,z⟩; exact ⟨y,z⟩
    · rintro ⟨y,z⟩; exact ⟨b,y,rfl,z⟩
  rw [h,diagnosis,EventKeys.distinct_iff,←title_iff]
  apply and_congr_right
  intro k
  have q := ((bankTitle f u b e).mp k).2.1.2.1
  exact and_congr_right (fun _ => and_iff_right ((sameBook ..).mp q))

theorem preservation (f x u b a r) (e : f.episode=.paidBy u) :
    inspect f x=some (.posted b (.reply (.examined b a r))) ↔
      EventKeys.Unique (keys u x) ∧ resume f x=some (.reply (.examined b a r)) := by
  rw [examined f x u b a r e,continue_iff f u x b a r e,title_iff]
  exact and_left_comm

theorem once {f x u b a r} (e : f.episode=.paidBy u)
    (p : inspect f x=some (.posted b (.reply (.examined b a r)))) :
    EventKeys.disjoint [u.proposal] (laterSteps x)=true ∧
    EventKeys.disjoint [u.posting.debit.wire] (laterSteps x)=true ∧
    EventKeys.Unique ((laterSteps x).map Item.uid) ∧
    a.credited + a.openAmount = u.proposal.what.amount ∧
    (∃ n, Received b x.offer.time x.accepted n ∧ a.credited+a.extra=n) := by
  obtain ⟨g,t⟩ := (preservation f x u b a r e).mp p
  obtain ⟨_,w,k,m,paid,h,_⟩ := later f x b a r t
  rw [e] at k
  cases k
  have j := ((bankTitle f u b e).mp (later _ _ _ _ _ t).1).2.2
  have sz : b.units=decrease u.posting := by rw [j];rfl
  unfold keys at g
  cases g with
  | add a b =>
    cases b with
    | add c d =>
      rw [EventKeys.disjoint_iff,EventKeys.disjoint_iff]
      refine ⟨?_,?_,d,h.trans (sz.symm.trans m),paid⟩
      · intro y hy z hz
        simp at hy
        subst y
        exact fun eq => a (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,eq.symm⟩))
      · intro y hy z hz
        simp at hy
        subst y
        exact fun eq => c (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

end Dogma.Gain.Accident.Entries
