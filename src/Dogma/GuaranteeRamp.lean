import Dogma.GuaranteeArithmetic
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail



structure Ramp where
  start : Nat
  step : Nat
  deriving Repr, DecidableEq

def Stable (u : Nat → Nat) (a : Ramp) :=
  ∀ n, a.start ≤ n → u (n+1)=u n + a.step

def join (a b : Ramp) : Ramp := ⟨max a.start b.start,a.step+b.step⟩
def lower (a b : Ramp) (f g : Nat → Nat) : Ramp :=
  let s := max a.start b.start
  let n := if b.step<a.step then g s-f s else if a.step<b.step then f s-g s else 0
  ⟨s+n,a.step-b.step⟩
def cap (a : Ramp) (k : Nat) : Ramp :=
  ⟨if a.step=0 then a.start else a.start+k,0⟩

theorem plus {f g a b} (h : Stable f a) (j : Stable g b) :
    Stable (fun n => f n + g n) (join a b) := by
  intro n m
  simp only [join] at m ⊢
  rw [h n (by omega),j n (by omega)]
  omega

theorem gain {f g a b} (h : Stable f a) (j : Stable g b)
    {s : Nat} (p : a.start ≤ s) (q : b.start ≤ s) (grow : b.step<a.step)
    (n) (after : s≤n) : g n + (n-s) + f s ≤ f n + g s := by
  induction n with
  | zero => have e : s=0 := by omega
            subst s
            omega
  | succ n ih =>
    by_cases z : s=n+1
    · subst s
      omega
    have i := ih (by omega)
    rw [h n (by omega),j n (by omega)]
    omega

theorem minus {f g a b} (h : Stable f a) (j : Stable g b) :
    Stable (fun n => f n - g n) (lower a b f g) := by
  intro n m
  simp only [lower] at m ⊢
  let s := max a.start b.start
  have l : a.start ≤ s := Nat.le_max_left ..
  have r : b.start ≤ s := Nat.le_max_right ..
  have t : s≤n := by change max a.start b.start≤n; omega
  rw [h n (by omega),j n (by omega)]
  by_cases c : b.step<a.step
  · have z := gain h j l r c n t
    rw [if_pos c] at m
    dsimp only [s] at z
    omega
  rw [if_neg c] at m
  by_cases d : a.step<b.step
  · have z := gain j h r l d n t
    rw [if_pos d] at m
    dsimp only [s] at z
    omega
  omega

theorem bounded {f a} (h : Stable f a) (k : Nat) :
    Stable (fun n => min k (f n)) (cap a k) := by
  intro n m
  simp only [cap] at m ⊢
  by_cases zero : a.step=0
  · rw [if_pos zero] at m
    rw [h n m,zero]
    simp
  rw [if_neg zero] at m
  have flat : Stable (fun _ => 0) ⟨0,0⟩ := fun _ _ => rfl
  have z := gain h flat (Nat.le_refl _) (Nat.zero_le _) (by exact Nat.pos_of_ne_zero zero) n (by omega)
  rw [h n (by omega)]
  omega

theorem flat {f a} (h : Stable f a) (same : f (a.start+1)=f a.start)
    (n) (after : a.start≤n) : f n=f a.start := by
  have step := h a.start (Nat.le_refl _)
  induction n with
  | zero => have z : a.start=0 := by omega
            rw [z]
  | succ n ih =>
    by_cases p : a.start=n+1
    · rw [p]
    rw [h n (by omega),ih (by omega)]
    omega

end Dogma.Guarantee.Settlement.Tail
