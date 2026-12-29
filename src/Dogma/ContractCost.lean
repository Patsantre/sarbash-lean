import Dogma.Costs


set_option autoImplicit false
namespace Dogma.Costs

def basisOf (b : Bond) (clause : Option Evidence) : Bool :=
  (b.basis == Ground.agreement) == clause.isSome

def interpret (b : Bond) (f : Freight) (law : Bool) (clause : Option Evidence)
    (force : Evidence) : Option (List (Person × Nat)) :=
  if basisOf b clause then some (candidates b f law (clause.getD .no) force)
  else none

def permits (b : Bond) (clause : Option Evidence) (c : Bool) : Prop :=
  (b.basis = Ground.agreement ∧ ∃ x, clause = some x ∧ x.allows c = true) ∨
  (b.basis ≠ Ground.agreement ∧ clause = none ∧ c = false)

theorem rule (b : Bond) (f : Freight) (law : Bool) (clause : Option Evidence)
    (force : Evidence) (p n : Nat) :
    (∃ xs, interpret b f law clause force = some xs ∧ (p,n) ∈ xs) ↔
    ∃ c m, permits b clause c ∧ force.allows m = true ∧ partOf f ∧ n = f.expense ∧
      p = (if c ∧ ¬(law ∧ m) then b.creditor else b.debtor) := by
  by_cases h : b.basis = Ground.agreement <;> cases clause <;>
    simp [interpret,basisOf,candidates_iff,h,permits,Evidence.allows]

theorem unsupported (b : Bond) (f : Freight) (law : Bool) (x m : Evidence)
    (h : b.basis ≠ Ground.agreement) : interpret b f law (some x) m = none := by
  simp [interpret,basisOf,h]

def tort := {sale with basis := .injury}
theorem controls :
    interpret sale (cargo 12) false (some .unknown) .no = some [(10,12),(20,12)] ∧
    interpret sale (cargo 12) false (some .no) .no = some [(10,12)] ∧
    interpret sale (cargo 12) false (some .conflict) .no = some [] ∧
    interpret tort (cargo 12) false (some .yes) .no = none ∧
    interpret tort (cargo 12) false none .no = some [(10,12)] ∧
    interpret sale (cargo 12) false none .no = none := by decide
end Dogma.Costs
