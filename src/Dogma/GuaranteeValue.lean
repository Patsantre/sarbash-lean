import Dogma.Performance
import Obligations.IndependentGuarantee



set_option autoImplicit false
namespace Dogma.Guarantee
open Obligations.IndependentGuarantee

abbrev Feed := Key → Nat → Option Nat
abbrev Price := Quantity Key

def Value (f : Feed) (d : Nat) : Price → Nat → Prop
  | .fixed k,n => n=k
  | .observed k,n => f k d=some n
  | .add x y,n => ∃ a b, Value f d x a ∧ Value f d y b ∧ n=a+b
  | .subtract x y,n => ∃ a b, Value f d x a ∧ Value f d y b ∧
      ((b ≤ a ∧ a=n+b) ∨ (a < b ∧ n=0))
  | .atMost k x,n => ∃ a, Value f d x a ∧ n=min k a
  | .fromDay k x y,n => (d < k ∧ Value f d x n) ∨ (k ≤ d ∧ Value f d y n)

theorem check_value (f : Feed) (d : Nat) (q : Price) (n : Nat) :
    q.eval f d=some n ↔ Value f d q n := by
  induction q generalizing n with
  | fixed k => simp [Quantity.eval,Value,eq_comm]
  | observed k => rfl
  | add x y hx hy =>
    simp only [Quantity.eval,Value,bind,Option.bind_eq_some,pure,Option.some.injEq,hx,hy]
    exact ⟨fun ⟨a,l,b,r,t⟩ => ⟨a,b,l,r,t.symm⟩, fun ⟨a,b,l,r,t⟩ => ⟨a,l,b,r,t.symm⟩⟩
  | subtract x y hx hy =>
    simp only [Quantity.eval,Value,bind,Option.bind_eq_some,pure,Option.some.injEq,hx,hy]
    exact ⟨fun ⟨a,l,b,r,t⟩ => ⟨a,b,l,r,by omega⟩,fun ⟨a,b,l,r,t⟩ => ⟨a,l,b,r,by omega⟩⟩
  | atMost k x ih =>
    simp only [Quantity.eval,Value,Option.map_eq_some',ih]
    exact ⟨fun ⟨a,l,r⟩ => ⟨a,l,r.symm⟩,fun ⟨a,l,r⟩ => ⟨a,l,r.symm⟩⟩
  | fromDay k x y hx hy =>
    by_cases h : d < k
    · simp [Quantity.eval,Value,h,Nat.not_le_of_gt h,hx]
    · simp [Quantity.eval,Value,h,Nat.le_of_not_lt h,hy]

theorem unique {f d q n m} (a : Value f d q n) (b : Value f d q m) : n=m := by
  rw [← check_value] at a b
  exact Option.some.inj (a.symm.trans b)

theorem missing (f d q) : Quantity.eval f d q=none ↔ ¬∃ n, Value f d q n := by
  simp only [← check_value]
  cases Quantity.eval f d q <;> simp

def change : Price := .fromDay 16 (.fixed 300) (.subtract (.fixed 400) (.observed 7))
def record (haveFeed : Bool) (d n : Nat) : Feed :=
  fun k t => if k=7 ∧ t=d ∧ haveFeed=true then some n else none

def prior (d n substitute : Nat) (haveFeed : Bool) :=
  let v := change.eval (record haveFeed d n) d
  let hyp := change.eval (record true d (if haveFeed then n else substitute)) d
  (v.isSome.toNat,v.getD 0,hyp.getD 9999)

theorem timed (d n : Nat) (haveFeed : Bool) :
    change.eval (record haveFeed d n) d = if d<16 then some 300
      else if haveFeed then some (400-n) else none := by
  cases haveFeed <;> simp [record,change,Quantity.eval]

def fixed : Price := .fixed 100
def lowered : Price := .subtract fixed (.observed 7)
def higher : Price := .atMost 140 (.add fixed (.observed 7))

theorem alteration :
    fixed.eval (record true 6 40) 6=some 100 ∧ lowered.eval (record true 6 40) 6=some 60 ∧
    lowered.eval (record true 6 100) 6=some 0 ∧ lowered.eval (record true 6 40) 5=none ∧
    higher.eval (record true 6 35) 6=some 135 ∧ higher.eval (record true 6 90) 6=some 140 ∧
    prior 15 80 20 false=(1,300,300) ∧ prior 16 80 20 false=(0,0,380) ∧
    prior 16 80 20 true=(1,320,320) ∧ prior 16 500 20 true=(1,0,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee
