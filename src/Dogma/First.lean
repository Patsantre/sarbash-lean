import Dogma.Performance



set_option autoImplicit false
namespace Dogma
namespace Trace
variable {α : Type}

theorem missing (p : α → Bool) (xs : List α) :
    xs.find? p = none ↔ ∀ e ∈ xs, p e ≠ true := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h,List.find?_cons,ih]

def First (p : Item α → Bool) (xs : List (Item α)) (x : Item α) :=
  x ∈ xs ∧ p x = true ∧
  ∀ y ∈ xs, p y = true → x.time.through y.time = true

theorem earliest (p : Item α → Bool) (xs : List (Item α)) (x : Item α)
    (ord : Admissible xs) : xs.find? p = some x ↔ First p xs x := by
  induction ord with
  | nil => simp [First]
  | cons a es tail sep ih =>
    rw [List.find?_cons]
    cases ha : p a with
    | false =>
      change es.find? p = some x ↔ _
      rw [ih]
      unfold First
      rw [List.mem_cons,List.forall_mem_cons]
      constructor
      · exact fun ⟨h,g,k⟩ => ⟨Or.inr h,g,(fun t => by rw [ha] at t; contradiction),k⟩
      · rintro ⟨(h|h),g,_,k⟩
        · rw [h,ha] at g; contradiction
        · exact ⟨h,g,k⟩
    | true =>
      change some a = some x ↔ _
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨List.mem_cons_self _ _,ha,?_⟩
        intro y hy _
        rw [Moment.through_iff]
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Or.inr ⟨rfl,Nat.le_refl _⟩
        · have h := (sep y hy).2
          omega
      · rintro ⟨m,_,h⟩
        rcases List.mem_cons.mp m with rfl|m
        · rfl
        · have s := (sep x m).2
          have g := (Moment.through_iff _ _).mp (h a (List.mem_cons_self _ _) ha)
          omega

def initial (p : Item α → Bool) (xs : List (Item α)) :=
  if ordered xs then xs.find? p else none

theorem initial_iff (p : Item α → Bool) (xs : List (Item α)) (x : Item α) :
    initial p xs = some x ↔ Admissible xs ∧ First p xs x := by
  unfold initial
  by_cases h : Admissible xs
  · rw [if_pos ((ordered_iff _).mpr h),earliest _ _ _ h]
    simp [h]
  · simp [ordered_iff,h]

theorem initial_absent (p : Item α → Bool) (xs : List (Item α)) (h : Admissible xs) :
    initial p xs = none ↔ ∀ x ∈ xs, p x ≠ true := by
  simp only [initial,(ordered_iff _).mpr h,if_true,missing]

end Trace
end Dogma
