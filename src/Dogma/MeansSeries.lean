import Dogma.MeansMaximum
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset




def Inside (d : Facts) (s : Register.Ledger) (b : Bal) :=
  b.left ≤ (initial d s).left ∧ b.counter ≤ (initial d s).counter

def CanTake (p : Rule) (d : Facts) (t : Moment) (w : World) (b : Bal) (n : Nat) :=
  ∃ requested, Hearing.applyLimit p.hearing (trial p d t requested w) t b = some (after b n)

theorem canTake_iff (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (b : Bal) (inside : Inside d s b) (n : Nat) (pos : 0<n) :
    CanTake p d t w b n ↔ n ≤ b.left ∧ n ≤ b.counter ∧ n ≤ ceiling p d t s w := by
  unfold Inside at inside
  rw [requested p d t s w n pos, test p d t w n pos]
  constructor
  · rintro ⟨q,k⟩
    obtain ⟨ok,h⟩ := (Hearing.success _ _ _ _ _ (change b n pos)).mp k
    change Consumed b (after b n) q at h
    obtain ⟨z,_,_,a,c,_,e,_⟩ := h
    simp only [after] at a c e
    obtain ⟨o,r⟩ := (test p d t w q (by omega)).mp ok
    exact ⟨by omega,by omega,⟨o,fun v y => by have := r v y;omega⟩,by omega,by omega⟩
  · rintro ⟨x,y,k,_⟩
    refine ⟨n,(Hearing.success _ _ _ _ _ (change b n pos)).mpr
      ⟨(test p d t w n pos).mpr k,?_⟩⟩
    change Consumed b (after b n) n
    exact ⟨n,pos,Nat.le_refl _,by simp only [after];omega,by simp only [after];omega,
      rfl,rfl,Or.inl rfl⟩

inductive Walk (p : Rule) (d : Facts) (t : Moment) (w : World) : Bal → Nat → Nat → Prop where
  | stop (b : Bal) (k : Nat) : Walk p d t w b k 0
  | step {b : Bal} {n k z : Nat} (pos : 0<n) (go : CanTake p d t w b n)
      (rest : Walk p d t w (after b n) k z) : Walk p d t w b (k+1) (n+z)

theorem smaller (d : Facts) (s : Register.Ledger) (b : Bal) (n : Nat)
    (inside : Inside d s b) : Inside d s (after b n) := by
  simp only [Inside,after] at *;omega

theorem walk_iff (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (b : Bal) (inside : Inside d s b) (k z : Nat) :
    Walk p d t w b k z ↔ z ≤ b.left ∧ z ≤ b.counter ∧ z ≤ k * ceiling p d t s w := by
  induction k generalizing b z with
  | zero =>
    simp only [Nat.zero_mul]
    constructor
    · intro h;cases h;simp
    · rintro ⟨_,_,k⟩;rw [Nat.eq_zero_of_le_zero k];exact .stop _ _
  | succ k ih =>
    rw [Nat.succ_mul]
    constructor
    · intro h
      cases h with
      | stop => simp
      | @step _ n _ z pos go rest =>
        have a := (canTake_iff p d t s w b inside n pos).mp go
        have h := (ih _ (smaller _ _ _ n inside) z).mp rest
        simp only [after] at h;omega
    · intro h
      by_cases zero : z=0
      · subst z;exact .stop _ _
      let c := ceiling p d t s w
      have pc : 0<c := by
        by_cases e : ceiling p d t s w=0
        · simp [e] at h;omega
        · dsimp only [c];omega
      let n := min z c
      have front : (n=z ∨ n=c) ∧ n≤z ∧ n≤c := by
        by_cases f : z≤c
        · simp [n,Nat.min_eq_left f,f]
        · have j : c≤z := by omega
          simp [n,Nat.min_eq_right j,j]
      have pos : 0<n := by omega
      have go := (canTake_iff p d t s w b inside n pos).mpr ⟨by omega,by omega,front.2.2⟩
      have rest := (ih _ (smaller _ _ _ n inside) (z-n)).mpr (by
        simp only [after];simp only [c] at front
        generalize k * ceiling p d t s w = quantity at h ⊢;omega)
      have eq : z=n+(z-n) := by omega
      rw [eq]
      exact .step pos go rest

inductive Repeat where
  | once | separate (atMost : Nat) | collective (atMost : Nat)
  deriving Repr, DecidableEq

def maxNet (r : Repeat) (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger) (w : World) :=
  let n := ceiling p d t s w
  match r with
  | .once => n
  | .separate k => min (total d s) (k*n)
  | .collective k => if k=0 then 0 else n

theorem maxSeparate (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (k z : Nat) :
    z ≤ maxNet (.separate k) p d t s w ↔ Walk p d t w (initial d s) k z := by
  rw [walk_iff p d t s w _ (by simp [Inside])]
  simp only [maxNet,total,initial]
  omega

theorem maxCollective (p : Rule) (d : Facts) (t : Moment) (s : Register.Ledger)
    (w : World) (k z : Nat) :
    z ≤ maxNet (.collective k) p d t s w ↔
    Walk p d t w (initial d s) k z ∧ z ≤ ceiling p d t s w := by
  rw [← maxSeparate]
  have := bounded p d t s w
  cases k with
  | zero => simp only [maxNet,Nat.zero_mul,if_true];omega
  | succ k =>
    simp only [maxNet,Nat.succ_mul,Nat.succ_ne_zero,if_false]
    constructor
    · intro h;exact ⟨Nat.le_min.mpr ⟨Nat.le_trans h this,Nat.le_trans h (Nat.le_add_left _ _)⟩,h⟩
    · exact And.right
end Dogma.Secondary.Means.Instant
