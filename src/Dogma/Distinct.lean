import Dogma.First


set_option autoImplicit false
namespace Dogma.Many
variable {α : Type}

inductive Distinct : List α → Prop
  | nil : Distinct []
  | cons {x : α} {xs : List α} (notAgain : x ∉ xs) (tail : Distinct xs) : Distinct (x::xs)

def distinct [DecidableEq α] : List α → Bool
  | [] => true
  | x::xs => decide (x ∉ xs) && distinct xs

theorem distinct_iff [DecidableEq α] (xs : List α) : distinct xs = true ↔ Distinct xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [distinct,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨m,h⟩ => .cons m h,fun h => by cases h with | cons m t => exact ⟨m,t⟩⟩

theorem persists (p : α → Bool) (xs ys : List α) (x : α) (h : xs.find? p = some x) :
    (xs ++ ys).find? p = some x := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rw [List.find?_cons] at h
    rw [List.cons_append,List.find?_cons]
    cases u : p a <;> simp [u] at *
    · exact ih h
    · exact h

theorem initial_unique (p : Item α → Bool) (xs : List (Item α)) (x y : Item α)
    (h : Trace.Admissible xs) (a : Trace.First p xs x) (b : Trace.First p xs y) : x = y := by
  have f := Trace.earliest p xs
  exact Option.some.inj (((f _ h).mpr a).symm.trans ((f _ h).mpr b))

theorem initial_stays (p : Item α → Bool) (xs ys : List (Item α)) (x : Item α)
    (old : Trace.initial p xs = some x) (ok : Trace.Admissible (xs ++ ys)) :
    Trace.initial p (xs ++ ys) = some x := by
  obtain ⟨h,a⟩ := (Trace.initial_iff _ _ _).mp old
  rw [Trace.initial,if_pos ((Trace.ordered_iff _).mpr ok)]
  exact persists _ _ _ _ ((Trace.earliest _ _ _ h).mpr a)

end Dogma.Many
