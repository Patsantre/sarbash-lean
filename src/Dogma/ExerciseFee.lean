import Dogma.ExitFee
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Unilateral
structure Measure where
  effect : Option Act
  short : Nat
  excess : Nat
  deriving Repr, DecidableEq

def reflect (act : Act) (z : Statement) : Measure :=
  ⟨if z.effective then some act else none,z.remaining,z.returnedForReview⟩

def resolveFee (v : Reading) (s : Scope) (q : Question) (f : Fee) (d : AccountAt) :=
  if EventKeys.disjoint d.notice d.paid then (charges v s q f d).map (reflect q.act)
  else none

theorem measure_iff (v s q f d r) :
    resolveFee v s q f d = some r ↔
    (∀ e ∈ d.notice, ∀ p ∈ d.paid, e.uid ≠ p.uid) ∧
    ∃ z, charges v s q f d = some z ∧ r = reflect q.act z := by
  unfold resolveFee
  rw [← EventKeys.disjoint_iff]
  by_cases h : EventKeys.disjoint d.notice d.paid = true
  · cases a : charges v s q f d <;> simp [a,h]
    exact eq_comm
  · simp [h]

theorem effect_iff (q : Question) (z : Statement) (a : Act) :
    (reflect q.act z).effect = some a ↔ z.effective = true ∧ a = q.act := by
  cases h : z.effective <;> simp [reflect,h,eq_comm]

theorem noExit (v s q f d r) (h : resolveFee v s q f d = some r)
    (k : q.act = .alter) : r.effect ≠ some .leave := by
  obtain ⟨_,z,_,rfl⟩ := (measure_iff ..).mp h
  rw [Ne,effect_iff,k]
  simp

def amend := {monthly with kind := .alter}
def writing := {scenario with notice := [{sent with what := required variation}]}
theorem bothMeasures :
    resolveFee .notAll .quotation lease monthly scenario = some ⟨some .leave,20,0⟩ ∧
    resolveFee .notAll .quotation variation amend writing = some ⟨some .alter,20,0⟩ ∧
    resolveFee .notAll .quotation variation amend scenario = none ∧
    resolveFee .notAll .quotation variation {amend with when := .advance} writing =
      some ⟨none,20,0⟩ ∧
    resolveFee .notAll .quotation variation {amend with when := .advance}
      {writing with paid := [item 30]} = some ⟨some .alter,0,0⟩ ∧
    resolveFee .notAll .quotation lease inKind scenario = none ∧
    resolveFee .notAll .gloss lease inKind scenario = some ⟨some .leave,1,0⟩ ∧
    resolveFee .notAll .quotation lease monthly {scenario with paid := [{item 30 with uid := 9}]} =
      none := by decide
end Dogma.Unilateral
