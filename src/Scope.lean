import Surety


set_option autoImplicit false
namespace Life.VScope
open Surety

theorem mustPass {s : Contract} (sub : s.subsidiary = true)
    (c : Cover) (amt base : Option Money) (br : Option Bool) (g : Gate)
    {n : Money} (positive : 0 < n)
    (result : maximum (access (some s) c amt br g) amt base = some n) :
    g = .pass := by
  simp [access,sub] at result
  repeat' split at result
  all_goals try simp [maximum] at result
  all_goals try rfl
  all_goals exact False.elim ((Nat.ne_of_gt positive) result.symm)

theorem knownFailure {s : Contract} (sub : s.subsidiary = true)
    (filters : Filters) (bar : Obstacle) (c : Cover) (amt base : Option Money)
    (br : Option Bool) {n : Money}
    (result : maximum (access (some s) c amt br (gate filters (some false) bar))
      amt base = some n) : n = 0 := by
  cases Nat.eq_zero_or_pos n with
  | inl h => exact h
  | inr h =>
    have bad := mustPass sub c amt base br _ h result
    simp [gate] at bad




def allocation (r d x u : Nat) : Prop := u ≤ d ∧ u ≤ x ∧ x-u ≤ r-d

theorem interval {r d x : Nat} (size : d ≤ r) (paid : x ≤ r) :
    (∀ u, allocation r d x u → d-x ≤ d-u ∧ d-u ≤ min d (r-x)) ∧
    (∃ u, allocation r d x u ∧ d-u = d-x) ∧
    (∃ u, allocation r d x u ∧ d-u = min d (r-x)) := by
  constructor
  · intro u ok
    unfold allocation at ok
    omega
  constructor
  · exact ⟨min d x, by unfold allocation; omega, by omega⟩
  · exact ⟨x - (r-d), by unfold allocation; omega, by omega⟩

theorem twoAllocations :
    allocation 100 20 20 20 ∧ allocation 100 20 20 0 ∧
    (20-20 : Nat) ≠ min 20 (100-20) := by unfold allocation; decide

end Life.VScope
