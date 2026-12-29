import EqDPost
set_option autoImplicit false
namespace Compare.D
open Obligations Obligations.DebtAssumption Obligations.PluralObligation
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def acc (x r : Nat) : InternalBalance Nat := {transferred := x,reimbursed := r}

theorem oldInternal (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    (fileN n x).internalAt cut cut = .ok (acc x 0) ∧
    ∀ r, (fileN n x [repay r]).internalAt cut cut =
      if r ≤ x then .ok (acc x r) else .error .internalAccount := by
  obtain ⟨h,h'⟩ := oldRun n x pos le
  constructor
  · unfold File.internalAt
    rw [h]
    change Except.ok (acc (0+x) 0) = _
    simp
  intro r
  have rows : (fileN n x [repay r]).rows cut = .ok [outRow x,payRow r] := rfl
  simp only [File.internalAt,h' r, rows,booked, List.isEmpty, Bool.not_false, Bool.not_true,
    List.map,outRow,payRow, forIn,List.forIn,List.forIn.loop,
    pure,Except.pure,bind,Except.bind,↓reduceIte,Bool.false_eq_true]
  simp only [List.lookup,beq_self_eq_true]
  split <;> rename_i big <;> split at big <;> rename_i first
  all_goals
    change (Except.ok (.yield (acc (0+x) 0)) : Except Problem (ForInStep (InternalBalance Nat))) = _ at first
    try contradiction
  all_goals
    cases Except.ok.inj first
    simp only [show (fileN n x [repay r]).agreement.ref.original = 2 from rfl,
      show (fileN n x [repay r]).agreement.ref.incoming = 3 from rfl,
      show (fileN n x [repay r]).debt.claim.item = 1 from rfl,InternalBalance.remaining,acc,
      bne_self_eq_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      Nat.zero_add,Nat.sub_zero] at big
    by_cases good : r ≤ x
    · simp [good,Nat.not_lt.mpr good] at big ⊢ <;> exact big.symm
    · simp [good,Nat.lt_of_not_ge good] at big ⊢ <;> exact big.symm
end Compare.D
