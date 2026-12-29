import Dogma.DamagesJoint
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)

def outstanding (v : Order) (r : DamagesRule) (p d : Nat) (h : Option Nat) (x y : Nat) :=
  let pair := remaining v r p d h x y
  pair.1 + pair.2

def advantage (v p d h x y) :=
  outstanding v .cumulative p d h x y - outstanding v .offset p d h x y

theorem sumOfBoth (v p d h x y) :
    outstanding v .cumulative p d h x y=p-x+(ceiling h d-y) := by
  cases v <;> cases h <;>
    simp [outstanding,remaining,left,base,before,ceiling,Option.elim,
      DamagesRule.split,DamagesRule.remaining] <;> omega

theorem credited (v p d h x y) :
    outstanding v .offset p d h x y=p+(base v .offset p d h).damages-(x+y) :=
  (total v p d h x y).1

theorem gap (v p d h) :
    (base v .offset p d h).damages≤ceiling h d ∧
    ceiling h d-(base v .offset p d h).damages≤min p d := by
  cases v <;> cases h <;> simp [base,before,ceiling,Option.elim,DamagesRule.split] <;> omega

theorem weak (v p d h x y) :
    outstanding v .offset p d h x y≤outstanding v .cumulative p d h x y := by
  rw [sumOfBoth,credited]
  have q := (gap v p d h).1
  omega

theorem sharp (v p d h x y) (px : x≤p) (dy : y≤ceiling h d) :
    advantage v p d h x y=
      min (p+ceiling h d-(x+y)) (ceiling h d-(base v .offset p d h).damages) ∧
    advantage v p d h x y≤min p d := by
  have l := gap v p d h
  rw [advantage,sumOfBoth,credited]
  omega

theorem noLimit (v p d) : advantage v p d none 0 0=min p d := by
  have k := (sharp v p d none 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
  cases v <;> rw [k] <;> simp [ceiling,base,before,DamagesRule.split,Option.elim] <;> omega

theorem limits (v p d h) :
    (base v .offset p d (some h)).damages<ceiling (some h) d ↔
    0<p ∧ 0<d ∧ 0<h ∧ (v=.before ∨ d-p<h) := by
  cases v <;> simp [base,before,ceiling,Option.elim,DamagesRule.split] <;> omega

theorem larger (v p d h x y) (px : x≤p) (dy : y≤min d h) :
    outstanding v .offset p d (some h) x y < outstanding v .cumulative p d (some h) x y ↔
    0<p ∧ 0<d ∧ 0<h ∧ (v=.before ∨ d-p<h) ∧ x+y<p+min d h := by
  have proof := (sharp v p d (some h) x y px dy).1
  have e := limits v p d h
  change _ < min d h ↔ _ at e
  change _ = min (p+min d h-(x+y)) (min d h-_) at proof
  unfold advantage at proof
  have k : outstanding v .offset p d (some h) x y < outstanding v .cumulative p d (some h) x y ↔
      (base v .offset p d (some h)).damages<min d h ∧ x+y<p+min d h := by omega
  rw [k,e]
  simp only [and_assoc]

end Dogma.Injury.Selection.Incentive
