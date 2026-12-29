import EqDReturn
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def withN (n x r : Nat) := paidN n x r (move x)
def paidAnswer (n x r : Nat) : Answer :=
  let h := (withN n x r).raw
  ⟨h,withPay x,paidBook n x r,Life.Surety.report h
    (facts h (withPay x) (paidBook n x r) true) (paidFrame x r),none⟩

theorem paidLedger (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (rp : 0 < r) :
    Ledger.evaluate (withN n x r).raw (ledger (withN n x r).raw (withPay x)) =
     if r ≤ x then .ok (paidBook n x r) else .error (.recoveryOverrun 4 3 r x) := by
  have front : run (terms n) (qualify (withPay x)) (.initial (terms n)) [opening,pact,outlay x] =
      .ok (nBook n x) := by
    cases x with
    | zero => omega
    | succ x => rfl
  change run (terms n) (qualify (withPay x)) (.initial (terms n))
    ([opening,pact,outlay x] ++ [repay r]) = _
  rw [run_append,front]
  simp only [run,payStep n x r pos le rp]
  by_cases good : r ≤ x <;> simp [good]

theorem paidValidate (n x r : Nat) :
    Life.Surety.validate (withN n x r).raw
      (facts (withN n x r).raw (withPay x) (paidBook n x r) true) =
      .ok (paidFrame x r) := by
  have scan : Life.Surety.scan (withN n x r).raw.terms [] {} (visible (withN n x r).raw) =
      .ok (paidFrame x r) := rfl
  have bal : (paidBook n x r).remaining ≤ (withN n x r).raw.terms.principal := Nat.sub_le n x
  have used : (paidBook n x r).creditedBy .surety = 0 := rfl
  simp only [Life.Surety.validate,facts,scan,used,pure,Except.pure,bind,Except.bind,
    Option.getD, Nat.zero_add, Nat.not_lt.mpr bal, decide_False, ↓reduceIte]
  rfl

theorem paidResult (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (rp : 0 < r) :
    Model.evaluate (withN n x r) = if r ≤ x then .ok (paidAnswer n x r)
      else .error (.money (.recoveryOverrun 4 3 r x)) := by
  have book := paidLedger n x r pos le rp
  split
  · rename_i h
    rw [if_pos h] at book
    apply (graph _ _).mpr
    refine ⟨rfl,rfl,rfl,rfl,rfl,book,?_,rfl⟩
    change Life.Surety.evaluate (withN n x r).raw
      (facts (withN n x r).raw (withPay x) (paidBook n x r) true) = _
    unfold Life.Surety.evaluate
    rw [paidValidate]; rfl
  rename_i bad
  rw [if_neg bad] at book
  have prep : Timeline.prepare (withN n x r).raw = .ok (withN n x r).raw := rfl
  have watched : observed (withN n x r) = true := rfl
  have marks : markFaults (withN n x r).raw.terms (withPay x) (withN n x r).raw.events = none := rfl
  have valid : transferFault (debt (withN n x r).raw (withPay x)) = none := rfl
  simp only [Model.evaluate,prep,watched,↓reduceIte,show (withN n x r).rules = withPay x from rfl,
    onSlice,marks,valid,book]

theorem paidReview (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (within : r ≤ x) :
    (paidAnswer n x r).review 3 (move x) = .ok ⟨3,move x,3,2,x,r⟩ := by
  change Model.review (withN n x r).raw (withPay x) (paidBook n x r) 3 (move x) = _
  have look : (paidBook n x r).lookup 3 = some (cashLine n x) := rfl
  have fit : fits (withN n x r).raw (withPay x) (cashLine n x) (move x) = true := rfl
  have same : (paidBook n x r).terms = terms n := rfl
  have funds : (cashLine n x).bearer = some 3 := rfl
  have credit := (nFigures n x).2.2.2.2.trans (Nat.min_eq_right le)
  have award : entitlement (terms n) (paidBook n x r) (cashLine n x) (move x) = .ok (2,x) := by
    simp [entitlement,move,attribution,credit,Path.pool,funds,
      show (cashLine n x).event.fact = .paid 3 1 2 x from rfl,terms,VChecks.t,Nat.ne_of_gt pos,
      pure,Except.pure,bind,Except.bind]
  have compat : (paidBook n x r).entries.all (fun l => l.compatible 3 (move x)) = true := by
    simp [paidBook,nBook,Book.post,cashLine,Line.compatible]
  have got : (paidBook n x r).reimbursed 3 (move x).pool = r := by
    simp [paidBook,nBook,Book.post,Book.reimbursed,total,cashLine,Line.reimbursed,
       Line.amount,repay,VChecks.e]
  simp [Model.review,Ledger.review,look,fit,funds,same,award,compat,got,Nat.not_lt.mpr within,
    pure,Except.pure,bind,Except.bind]

end Compare.D
