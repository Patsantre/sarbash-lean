import Unified
import Batch11



namespace R2Extension
open SarbashR2


def narrow (s r v : Bool) :=
  fixed (verdict (.M2755 s (effective2755 r v)))

def residual := BoundaryC.M2761.positive
def cautious := BoundaryC.M2761.rival


def allowed (r v : Bool) := !v || r
def enlarged (s r v : Bool) : Option Bool :=
  if allowed r v && (residual r v s == cautious r v s)
  then narrow s r v
  else none

theorem residualIsFirst : ∀ s r v : Bool,
    residual r v s = (pair2755 s (effective2755 r v)).1 := by decide

theorem allFour : ∀ (s r v b : Bool),
    (enlarged s r v = some b ↔
      allowed r v = true ∧
      (s && effective2755 r v) = false ∧
      (pair2755 s (effective2755 r v)).1 = b ∧
      (pair2755 s (effective2755 r v)).2 = b ∧
      residual r v s = b ∧ cautious r v s = b) := by decide

theorem onlyRestriction : ∀ s r v b : Bool,
    enlarged s r v = some b → narrow s r v = some b := by decide

theorem exactLoss : ∀ s r v : Bool, allowed r v = true →
    (enlarged s r v ≠ narrow s r v ↔ s = false ∧ r = true ∧ v = true) := by decide


theorem distinctHistories :
    effective2755 false false = effective2755 true true ∧
    narrow false false false = some true ∧ narrow false true true = some true ∧
    enlarged false false false = some true ∧ enlarged false true true = none := by decide


theorem cannotCompress :
    ¬ ∃ f : Bool → Bool → Option Bool,
       ∀ s r v : Bool, allowed r v = true →
       f s (effective2755 r v) = enlarged s r v := by
  rintro ⟨f,h⟩
  have a : f false false = some true := h false false false rfl
  have b : f false false = none := h false true true rfl
  exact Option.noConfusion (a.symm.trans b)


theorem separateCover : ∀ n e a : Bool,
    let t : Transfer := ⟨false,true,true,n,e,a⟩
    (verdict (liability t) = .on ∧ enlarged false true true = none) ∧
    ((oldCover t).map verdict = some .fork ↔ n = true ∧ e = true ∧ a = false) := by decide
end R2Extension
#print axioms R2Extension.residualIsFirst
#print axioms R2Extension.allFour
#print axioms R2Extension.onlyRestriction
#print axioms R2Extension.exactLoss
#print axioms R2Extension.distinctHistories
#print axioms R2Extension.cannotCompress
#print axioms R2Extension.separateCover
