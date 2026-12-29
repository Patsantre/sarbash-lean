import Dogma.AssumedScope
set_option autoImplicit false
namespace Dogma.Assumption.ScopeOfRight
open Obligations.DebtAssumption
open Defence (Time)
abbrev Catalog := Rights Key Person
abbrev Rule := Exclusion Key
abbrev Kind := RightKind Key

def Live (rs : Catalog) (k : Kind) (t : Time) (e : Rule) :=
  e ∈ rs.excluded ∧ e.right=k ∧ t.before e.effective=false
def Settled (rs : Catalog) (k : Kind) (t u : Time) :=
  ∃ e, Live rs k t e ∧ u.before e.known=false
theorem scope (rs : Catalog) (k : Kind) (t u : Time) :
    (rs.includes rs.ref k t u=.ok true ↔ ¬∃ e,Live rs k t e) ∧
    (rs.includes rs.ref k t u=.ok false ↔ Settled rs k t u) := by
  rw [includes_iff,excluded_iff]
  simp [Live,Settled,and_assoc]

theorem three (rs : Catalog) (k : Kind) (t u : Time) :
    rs.includes rs.ref k t u=.ok true ∨ rs.includes rs.ref k t u=.ok false ∨
      rs.includes rs.ref k t u=.error .evidence := by
  simp only [Rights.includes,bne_self_eq_false,Bool.false_eq_true,if_false,pure,Except.pure]
  change (let r := if (relevant rs k t).any (fun e => !u.before e.known)
     then Except.ok false else if !(relevant rs k t).isEmpty then Except.error Problem.evidence
     else Except.ok true
     r=.ok true ∨ r=.ok false ∨ r=.error .evidence)
  dsimp only
  split <;> simp
  split <;> simp

theorem pending (rs : Catalog) (k : Kind) (t u : Time) :
    rs.includes rs.ref k t u=.error .evidence ↔
    (∃ e,Live rs k t e) ∧ ¬Settled rs k t u := by
  have s := scope rs k t u
  have far : (∃ e,Live rs k t e) ↔ rs.includes rs.ref k t u≠.ok true := by
    rw [Ne,s.1]; simp
  rw [far,←s.2]
  rcases three rs k t u with h|h|h <;> simp [h]

def Same (x y : Catalog) (k : Kind) :=
  ∀ e : Rule, e.right=k → (e∈x.excluded ↔ e∈y.excluded)

theorem localDecision (x y : Catalog) (k : Kind) (t u : Time) (s : Same x y k) :
    x.includes x.ref k t u=y.includes y.ref k t u := by
  have l (e) : Live x k t e ↔ Live y k t e := by
    by_cases h : e.right=k
    · simp [Live,h,s e h]
    simp [Live,h]
  have a : Settled x k t u ↔ Settled y k t u := by simp only [Settled,l]
  have g := scope x k t u
  have f := scope y k t u
  rcases three x k t u with i|i|i
  · rw [i]; apply Eq.symm; rw [f.1]; simpa only [l] using g.1.mp i
  · rw [i]; apply Eq.symm; rw [f.2,←a]; exact g.2.mp i
  · rw [i]; apply Eq.symm; rw [pending]; simpa only [a,l] using (pending ..).mp i
end Dogma.Assumption.ScopeOfRight
