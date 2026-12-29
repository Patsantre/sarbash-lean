



namespace B
structure Basis where
  ground : Bool
  barrier : Bool
  gross : Nat
  credited : Nat
  ceiling : Nat

def feasible (b : Basis) (n : Nat) : Prop :=
  n > 0 → b.ground = true ∧ b.barrier = false ∧ n + b.credited ≤ b.gross ∧ n ≤ b.ceiling
def best (b : Basis) (n : Nat) : Prop :=
  feasible b n ∧ ∀ k, feasible b k → k ≤ n

def amount (b : Basis) : Nat :=
  if b.barrier then 0 else if b.ground then min b.ceiling (b.gross - b.credited) else 0

theorem optimal (b : Basis) : best b (amount b) := by
  cases b with
  | mk g e a p l =>
    cases g <;> cases e <;> simp [amount,best,feasible] <;>
      (first | omega | (constructor <;> intros <;> omega) | (intros; omega))

theorem bound (b : Basis) (n : Nat) : best b n ↔ n = amount b := by
  constructor
  · intro h
    have o := optimal b
    exact Nat.le_antisymm (o.2 n h.1) (h.2 _ o.1)
  · rintro rfl
    exact optimal b

theorem common (a b : Basis) :
    (∃ n, best a n ∧ best b n) ↔ amount a = amount b := by
  simp only [bound]
  constructor
  · rintro ⟨n,rfl,h⟩
    exact h
  · intro h
    exact ⟨amount a, rfl, h⟩

theorem leastChange (a b : Basis) (h : amount a ≠ amount b) :
    ¬ (∃ n, best a n ∧ best b n) ∧ (∃ n, best a n) ∧ (∃ n, best b n) :=
  ⟨fun w => h ((common a b).mp w), ⟨_, optimal a⟩, ⟨_, optimal b⟩⟩
end B
