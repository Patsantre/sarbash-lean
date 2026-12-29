import Dogma.DamagesChoice
set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Penalty (DamagesRule Compensation)
open Forfeit.Court.Total (split)

inductive Order where | after | before deriving Repr, DecidableEq

def ceiling (law : Option Nat) (a : Nat) := law.elim a (min a)
def before (v : Order) (law : Option Nat) (a : Nat) :=
  if v==.before then ceiling law a else a
def base (v : Order) (r : DamagesRule) (p x : Nat) (law : Option Nat) : Compensation :=
  let z := r.split p (before v law x)
  ⟨z.penalty,ceiling law z.damages⟩

theorem limit (v r p x h) : (base v r p x (some h)).damages≤h := by
  exact Nat.min_le_right _ _
theorem penalty (v r p x h) : (base v r p x h).penalty=
    if r==.chooseLoss then 0 else p := by cases r <;> rfl
theorem times (p x h) :
    (base .after .offset p x (some h)).damages=min (x-p) h ∧
    (base .before .offset p x (some h)).damages=min x h-p ∧
    (min x h-p<min (x-p) h ↔ h<x ∧ 0<h ∧ 0<p ∧ p<x) := by
  simp [base,before,ceiling,Option.elim]; omega
theorem same (r p x h) (t : r≠.offset) :
    base .after r p x (some h)=base .before r p x (some h) := by
  cases r <;> simp [base,before,ceiling,Option.elim] at * <;> omega

def left (r : DamagesRule) (b : Compensation) (x y : Nat) :=
  (r.remaining b.penalty x b.damages y,r.remaining b.damages y b.penalty x)
def remaining (v r p d h x y) := left r (base v r p d h) x y

theorem common (r p d x y) :
    remaining .after r p d none x y=
      ((split .common r p d x y).leftFee,(split .common r p d x y).leftHarm) := by
  cases r <;> rfl
theorem total (v p d h x y) :
    let s := remaining v .offset p d h x y
    let a := (base v .offset p d h).damages
    s.1+s.2=p+a-(x+y) ∧ s.1=min (p+a-(x+y)) (p-x) ∧ s.2≤a := by
  simp only [remaining,left,Obligations.Penalty.DamagesRule.remaining,penalty]
  simp
  omega
theorem alternatives_differ (p d x y) :
    remaining .after .choosePenalty p d none x y=
      remaining .after .exclusive p d none x y := by rfl

def comparison (r p d x y) := remaining .after r p d none x y
def chosen (k : Nat) := if k==1 then DamagesRule.choosePenalty else DamagesRule.offset
theorem rows (k p d) :
    (∀ x y, comparison (chosen k) p d x y=comparison .exclusive p d x y) ↔
      k=1 ∨ p=0 ∧ d=0 := by
  by_cases e : k=1
  · simp [chosen,e]; intro x y; rfl
  simp only [chosen,show (k==1)=false by simp [e],Bool.false_eq_true,if_false,e,false_or]
  constructor
  · intro h
    have a := h 0 0
    have b := h 0 1
    simp [comparison,remaining,base,ceiling,before,left,Option.elim,
      Obligations.Penalty.DamagesRule.remaining] at a b
    omega
  rintro ⟨rfl,rfl⟩ x y
  simp [comparison,remaining,base,ceiling,before,left,Option.elim,
    Obligations.Penalty.DamagesRule.remaining]

def compare (d y k : Nat) :=
  let a := comparison (chosen k) 50 d 0 y
  let b := comparison .exclusive 50 d 0 y
  [a.1,a.2,b.1,(a==b).toNat,(k==1).toNat]

def legacy (d p h x y : Nat) :=
  let z := remaining .after .offset p d (some h) x y
  [z.1,z.2,z.1+z.2]

theorem noOverstatement (d p h x y) : legacy d p h x y=
    let s := p+min (d-p) h-(x+y)
    [min s (p-x),s-min s (p-x),s] := by
  have f := total .after p d (some h) x y
  rw [(show (base .after .offset p d (some h)).damages=min (d-p) h from (times p d h).1)] at f
  simp only [legacy,List.cons.injEq,and_true]
  omega
end Dogma.Injury.Selection
