import Dogma.CessionCalendar
import Obligations.ClaimScope
set_option autoImplicit false
namespace Dogma.Cession.Bundle
open Obligations.ClaimTransfer
inductive Insistence where | exact | available
  deriving Repr, DecidableEq

def satisfy (v : Insistence) (n requested : Nat) : Option Nat :=
  if n < requested ∧ v = .exact then none else some (min n requested)

theorem satisfy_iff (v : Insistence) (n requested k : Nat) :
    satisfy v n requested = some k ↔ (requested ≤ n ∨ v = .available) ∧
      k ≤ n ∧ k ≤ requested ∧ (k = n ∨ k = requested) := by
  by_cases h : n < requested <;> cases v <;> simp [satisfy,h] <;> omega

inductive Qualification where | voteAlone | agreesToSplit
  deriving Repr, DecidableEq



def qualifies (v : Qualification) (cash divisible hard yes : Bool) :=
  cash || (divisible && (!hard || (v == Qualification.agreesToSplit && yes)))

theorem qualifies_iff (v : Qualification) (cash divisible hard yes : Bool) :
    qualifies v cash divisible hard yes = true ↔
    cash = true ∨ divisible = true ∧ (hard = false ∨ v = .agreesToSplit ∧ yes = true) := by
  simp [qualifies]

theorem precise (s : Scale) (n k : Nat) :
    (Portion.fraction s.numerator s.denominator).resolve n = .ok k ↔
    amount s n = some k := by
  simp only [Portion.resolve,amount,Scale.exact]
  by_cases h : s.denominator=0
  · simp [h]; intro bad; cases bad
  · by_cases q : s.numerator ≤ s.denominator
    · have g : ¬ s.numerator > s.denominator := Nat.not_lt_of_le q
      have d : 0 < s.denominator := Nat.pos_of_ne_zero h
      by_cases w : n*s.numerator%s.denominator = 0 <;> simp [h,q,g,d,w] <;> first | (constructor; exact Except.ok.inj; exact congrArg Except.ok) | (intro bad; cases bad)
    · have g : s.numerator > s.denominator := Nat.gt_of_not_le q
      simp [h,q,g];intro bad; cases bad

def fixed (n : Nat) (divisible hard : Option Bool) : Scope :=
  {principal:=.amount n,divisible:=divisible,significantlyHarder:=hard}

theorem archive (cash divisible hard yes : Bool) :
    (fixed 4 (some divisible) (some hard)).divide 12 cash yes = .ok ⟨4,false⟩ ↔
    qualifies .agreesToSplit cash divisible hard yes = true := by
  cases cash <;> cases divisible <;> cases hard <;> cases yes <;>
    constructor <;> intro h <;> first | rfl | cases h

def portioned (cash consent paid clause ban : Nat) : Option (List Nat) :=
  let n := 100-paid
  let s : Scope := {principal:=if clause=1 then .amount 30 else .whole,statute:=if ban=1 then .prohibits else .ordinary}
  match s.divide n (cash==1) (consent==1) with
  | .ok a => if a.assigned=0 then some [0,3,n,0,paid] else
      some [1,6,a.assigned,n-a.assigned,paid]
  | .error .divisibilityEvidence => some [2,0,0,0,paid]
  | _ => none

def ratio (paid num den : Nat) :=
  let n := 100-paid
  match amount ⟨num,den⟩ n with
  | none => [if den=0 ∨ num>den then 3 else 2,0,0,n]
  | some k => [1,k,n-k,n]

def oneThird (cash divisible hard consent : Nat) : Option (List Nat) :=
  let d := if divisible=2 then none else some (divisible==1)
  let h := if hard=2 then none else some (hard==1)
  match (fixed 4 d h).divide 12 (cash==1) (consent==1) with
  | .ok x => some [1,x.assigned,12-x.assigned]
  | .error .divisibilityEvidence => some [2,0,0]
  | .error .burdenEvidence => some [3,0,0]
  | .error .burdensomeTitle => some [4,0,0]
  | _ => none
end Dogma.Cession.Bundle
