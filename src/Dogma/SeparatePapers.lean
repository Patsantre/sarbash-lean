import Dogma.SeparateTotals
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)




def inside (xs : List Cell) (m : Model.Recourse) :=
  xs.any fun x => decide (m ∈ x.history.actual.payments)

def missing (i : Integrated.Request) (f : Frame) (q : Question) (xs : List Cell) :=
  match f.stamp with
  | .certified => []
  | .conditional _ _ => f.book.answer.receipts.filter fun m =>
      !(inside xs m || own i f.book q xs m)

def assigned (i : Integrated.Request) (f : Frame) (q : Question) (xs : List Cell) :=
  f.book.answer.receipts.filter (own i f.book q xs)

def Explained (i : Integrated.Request) (f : Frame) (q : Question) (xs : List Cell) : Prop :=
  match f.stamp with
  | .certified => True
  | .conditional _ _ => ∀ m ∈ f.book.answer.receipts,
      (∃ x ∈ xs, m ∈ x.history.actual.payments) ∨ PersonalReturn i f.book q xs m

theorem gaps (i f q xs m) :
    m ∈ missing i f q xs ↔
      f.stamp ≠ .certified ∧ m ∈ f.book.answer.receipts ∧ ¬inside xs m = true ∧
        ¬PersonalReturn i f.book q xs m := by
  cases e : f.stamp <;> simp [missing,e,←own_iff,and_assoc,List.mem_filter]

theorem side_iff (i f q xs m) : m ∈ assigned i f q xs ↔
    m ∈ f.book.answer.receipts ∧ PersonalReturn i f.book q xs m := by
  simp [assigned,own_iff,List.mem_filter]

theorem complete_iff (i f q xs) : missing i f q xs = [] ↔ Explained i f q xs := by
  have covers (m) : inside xs m = true ↔ ∃ x ∈ xs, m ∈ x.history.actual.payments := by
    simp [inside,List.any_eq_true]
  have empty (rs : List Model.Recourse) : rs = [] ↔ ∀ m, m ∉ rs := by
    cases rs with
    | nil => simp
    | cons x xs =>
      exact ⟨nofun,fun g => False.elim (g x (by simp))⟩
  rw [empty]
  cases t : f.stamp with
  | certified => simp [missing,Explained,t]
  | conditional a w =>
    simp only [gaps,covers,Explained,t]
    constructor
    · intro h m y
      by_cases c : ∃ x ∈ xs, m ∈ x.history.actual.payments
      · exact .inl c
      · exact .inr (Classical.byContradiction (fun z => h m ⟨by simp,y,c,z⟩))
    · rintro h m ⟨_,y,c,z⟩
      exact (h m y).elim c z

theorem original (i f q xs) (a : Complete f.stamp f.book xs) : Explained i f q xs := by
  unfold Complete at a
  unfold Explained
  cases e : f.stamp <;> simp only [e] at a ⊢
  exact fun m h => .inl (a m h)

theorem necessary (i f q xs) (a : Explained i f q xs) (h : ¬Complete f.stamp f.book xs) :
    ∃ m, m ∈ assigned i f q xs := by
  unfold Complete at h
  unfold Explained at a
  cases e : f.stamp <;> simp only [e] at h a
  · exact False.elim (h trivial)
  · apply Classical.byContradiction
    intro no
    apply h
    intro m c
    exact (a m c).resolve_right fun w => no ⟨m,(side_iff ..).mpr ⟨c,w⟩⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
