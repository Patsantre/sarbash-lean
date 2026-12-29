import Dogma.AssignmentPostingTests
set_option autoImplicit false
namespace Dogma.Offset.Triangle.ByAssignment.Current.Window


structure Bar where
  since : Moment
  untilAt : Moment
  deriving DecidableEq, Repr

def candidates (lo : Moment) (xs : List Bar) := lo :: xs.map Bar.untilAt

def Clear (xs : List Bar) (t : Moment) :=
  ∀ b ∈ xs, b.since.through t = true → b.untilAt.through t = true

def Open (lo hi : Moment) (xs : List Bar) (t : Moment) :=
  lo.through t = true ∧ t.earlier hi = true ∧ Clear xs t

def free (lo hi : Moment) (xs : List Bar) :=
  (candidates lo xs).any (fun t => lo.through t && t.earlier hi &&
    xs.all (fun b => !b.since.through t || b.untilAt.through t))


theorem latest (lo t : Moment) (xs : List Bar) (h : lo.through t = true) :
    ∃ k ∈ candidates lo xs, lo.through k = true ∧ k.through t = true ∧
    ∀ b ∈ xs, b.untilAt.through t = true → b.untilAt.through k = true := by
  induction xs with
  | nil => exact ⟨lo,List.mem_cons_self _ _,by simp [Moment.through],h,by simp⟩
  | cons b bs ih =>
    obtain ⟨k,r,g,u,v⟩ := ih
    simp only [candidates,List.map_cons,List.mem_cons] at r ⊢
    by_cases take : b.untilAt.through t = true ∧ k.through b.untilAt = true
    · refine ⟨b.untilAt,.inr (.inl rfl),?_,take.1,?_⟩
      · have := take.2
        simp only [Moment.through_iff] at *;omega
      · rintro x (rfl|w) hx
        · simp [Moment.through]
        · have p := v x w hx
          have := take.2
          simp only [Moment.through_iff] at *;omega
    · refine ⟨k,r.imp_right Or.inr,g,u,?_⟩
      rintro x (rfl|w) hx
      · simp only [Moment.through_iff] at *;omega
      · exact v x w hx

theorem finite (lo hi xs) : free lo hi xs = true ↔ ∃ t, Open lo hi xs t := by
  have allow (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by cases x <;> cases y <;> decide
  simp only [free,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,allow]
  constructor
  · rintro ⟨t,_,⟨a,b⟩,c⟩
    exact ⟨t,a,b,c⟩
  · rintro ⟨t,a,b,c⟩
    obtain ⟨k,m,h,j,d⟩ := latest lo t xs a
    refine ⟨k,m,⟨h,?_⟩,?_⟩
    · simp only [Moment.through_iff,Moment.before_iff] at *;omega
    · intro x u v
      apply d x u
      apply c x u
      simp only [Moment.through_iff] at *;omega

end Dogma.Offset.Triangle.ByAssignment.Current.Window
