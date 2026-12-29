import Dogma.TransferExtent
set_option autoImplicit false
namespace Dogma

def throughZero : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::throughZero n

theorem throughZero_iff (m n : Nat) : m ∈ throughZero n ↔ m ≤ n := by
  induction n with
  | zero => simp [throughZero]
  | succ n ih => rw [throughZero,List.mem_cons,ih]; omega

end Dogma
