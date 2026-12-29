import Dogma.ProfitSteps
import Dogma.Estimate



set_option autoImplicit false
namespace Dogma.Injury.Preparation

structure Situation where
  demand : Nat
  margin : Nat
  fixed : Nat
  ordinary : Nat
  prepared : Nat
  outlay : Nat
  deriving DecidableEq, Repr

def profit (x : Situation) (take : Bool) : Nat :=
  min x.demand (if take then x.prepared else x.ordinary) * x.margin -
    (x.fixed + if take then x.outlay else 0)

def earns (x : Situation) (b : Bool) := decide (0<profit x b)

theorem earns_iff (x b) : earns x b=true ↔
    x.fixed + (if b then x.outlay else 0) <
      min x.demand (if b then x.prepared else x.ordinary) * x.margin := by
  simp [earns,profit]
  omega

def count (p : Situation → Bool) : List Situation → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + count p xs
def wins (b : Bool) := count fun x => earns x b
def gains := count fun x => !earns x false && earns x true
def losses := count fun x => earns x false && !earns x true

theorem bounded (p xs) : count p xs≤xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => cases k : p x <;> simp [count,k] <;> omega

theorem positive (p xs) : 0<count p xs ↔ ∃ x ∈ xs, p x=true := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    cases k : p x
    · simp [count,List.mem_cons,or_and_right,exists_or,ih,k]
    · exact ⟨fun _ => ⟨x,.head _,k⟩,fun _ => by simp [count,k]; omega⟩

theorem identity (xs : List Situation) :
    wins true xs + losses xs = wins false xs + gains xs := by
  unfold wins losses gains
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : earns x false <;> cases b : earns x true <;>
      simp [count,a,b] <;> omega

theorem improved (xs : List Situation) : wins false xs < wins true xs ↔
    losses xs < gains xs := by
  have := identity xs
  omega

theorem monotone (xs)
    (h : ∀ x ∈ xs, earns x false=true → earns x true=true) :
    wins false xs < wins true xs ↔
      ∃ x ∈ xs, earns x false=false ∧ earns x true=true := by
  have l : losses xs=0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨x,m,a⟩ := (positive _ _).mp pos
    simp at a
    have := h _ m a.1
    simp [this] at a
  rw [improved,l]
  simp [gains,positive]

def chance (xs : List Situation) (b : Bool) : Estimate.Odds :=
  ⟨wins b xs,xs.length⟩

theorem validChance (xs b) : Estimate.valid (chance xs b)=true ↔ xs≠[] := by
  have bd : wins b xs≤xs.length := bounded _ _
  simp [Estimate.valid,chance,bd]
  cases xs <;> simp

theorem noCost (x : Situation) (h : x.ordinary≤x.prepared) (e : x.outlay=0)
    (m : earns x false=true) : earns x true=true := by
  rw [earns_iff] at m ⊢
  have bound : min x.demand x.ordinary ≤ min x.demand x.prepared := by omega
  simp [e] at m ⊢
  exact Nat.lt_of_lt_of_le m (Nat.mul_le_mul_right x.margin bound)

end Dogma.Injury.Preparation
