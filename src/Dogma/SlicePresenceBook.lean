import Dogma.SlicePresence

set_option autoImplicit false
namespace Dogma.Deposit.Third.Slice.Present
open Presence
open Foreign (Tender)

def counted (r v f t d) (cut : Moment) :=
  if allow r v f t && matchesEntry f t d && d.receipt.time.through cut
  then d.receipt.what.units else 0

theorem counted_iff (r v f t d cut n) :
    (counted r v f t d cut=n ∧ 0<n) ↔
      Entitled r v f t ∧ Received f t d ∧ d.receipt.time.through cut=true ∧
      d.receipt.what.units=n := by
  unfold counted
  split <;> rename_i j <;> simp only [Bool.and_eq_true,allow_iff,received_iff] at j
  · have pos := (rangeOf ((allow_iff ..).mpr j.1.1)).1
    rw [←j.1.2.2.2.2.2.2.2] at pos
    exact ⟨fun h => ⟨j.1.1,j.1.2,j.2,h.1⟩,fun h => ⟨h.2.2.2,h.2.2.2 ▸ pos⟩⟩
  · exact ⟨fun h => False.elim (Nat.lt_irrefl _ (h.1.symm ▸ h.2)),
      fun h => False.elim (j ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩)⟩

theorem limit (r v f t d cut) : counted r v f t d cut ≤ f.debt.units := by
  unfold counted
  split
  · next w =>
    simp only [Bool.and_eq_true] at w
    have j := (received_iff ..).mp w.1.2
    rw [j.2.2.2.2.2.2]; exact (rangeOf w.1.1).2
  · exact Nat.zero_le _



theorem fresh (xs : List (Item Actor.Order)) (u : Nat) :
    ∃ n : Nat, u < n ∧ ∀ z ∈ xs, z.uid < n := by
  induction xs generalizing u with
  | nil => exact ⟨u + 1, Nat.lt_succ_self _, by simp⟩
  | cons x xs h =>
    obtain ⟨n,b,r⟩ := h (u+x.uid)
    refine ⟨n, by omega, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · subst z
      exact Nat.lt_of_le_of_lt (Nat.le_add_left x.uid u) b
    · exact r z h


theorem possible (r v f t) :
    allow r v f t=true ↔
      ∃ d, counted r v f t d f.date=t.frame.proposal.what.units ∧ 0<t.frame.proposal.what.units := by
  constructor
  · intro e
    obtain ⟨n,h,p⟩ := fresh (Actor.opened t.frame) t.frame.proposal.uid
    let d : Contribution := ⟨⟨n,f.debt.deal,f.date,⟨f.debt.key,
      t.frame.proposal.what.giver,f.office.who,f.debt.object,
      t.frame.proposal.what.units⟩⟩,f.debt.creditor,true⟩
    refine ⟨d,(counted_iff ..).mpr ⟨(allow_iff ..).mp e,?_,?_,rfl⟩⟩
    · have mode : f.debt.conduct=.doAct := by
        rcases ((allow_iff ..).mp e).2.2.2.2.2.2.2 with x|x <;> exact x.1.2.1
      exact ⟨rfl,rfl,rfl,Ne.symm (Nat.ne_of_lt h),fun z hz => Nat.ne_of_lt (p z hz),
        ⟨rfl,rfl,⟨rfl,rfl,mode,rfl,rfl⟩,(rangeOf e).1⟩,rfl⟩
    · exact (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  · rintro ⟨d,h⟩
    exact (allow_iff ..).mpr ((counted_iff ..).mp h).1

def decideBook (r : Approach) (v : Foreign.Reading) (f : File) (t : Tender)
    (ds : List Contribution) (cut : Moment) : Option Summary :=
  match ds with
  | [] => some ⟨groundsAt r v f t,0,f.debt.units⟩
  | [d] =>
    let n := counted r v f t d cut
    some ⟨groundsAt r v f t,n,f.debt.units-n⟩
  | _ => none

theorem recordedAt {r v f t ds cut z} (ok : decideBook r v f t ds cut=some z) :
    z.credited+z.left=f.debt.units ∧
    (∀ c k, (c,k) ∈ z.bases ↔ Entitled r v f t ∧ Foreign.Cause v t c ∧ Obstacle r f.context k) ∧
    (0<z.credited ↔ ∃ d, ds=[d] ∧ Entitled r v f t ∧ Received f t d ∧
      d.receipt.time.through cut=true ∧ d.receipt.what.units=z.credited) := by
  cases ds with
  | nil =>
    cases ok
    simp [allReasons]
  | cons d tail =>
    cases tail with
    | cons => cases ok
    | nil =>
      cases ok
      refine ⟨Nat.add_sub_of_le (limit ..),allReasons r v f t,?_⟩
      simp only [List.cons.injEq,and_true,exists_eq_left']
      simpa using (counted_iff r v f t d cut (counted r v f t d cut))

theorem referenceBook (v f t ds cut) :
    decideBook .physical v f t ds cut=report v f t ds cut := by
  cases ds with
  | nil => simp [decideBook,report,earlier]
  | cons d xs => cases xs <;> simp [decideBook,report,earlier,counted,amount,(physical ..).1]

end Dogma.Deposit.Third.Slice.Present
