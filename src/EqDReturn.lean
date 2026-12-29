import EqDZ
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

def move (x : Nat) := Path.incomingRight x false
def withPay (x : Nat) := {VChecks.p with reimbursements := [⟨4,3,move x⟩]}
def whyPay (x : Nat) := s!"отдельная гипотеза #{3}, {repr (move x)}"
def paidBook (n x r : Nat) := (nBook n x).post (repay r) (.reimbursement 3 (move x) 2 (whyPay x))
def paidFrame (x r : Nat) := {nFrame x with payments := [repay r,outlay x]}

theorem preReview (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    Model.review (caseN n x).raw (withPay x) (nBook n x) 3 (move x) =
      .ok ⟨3,move x,3,2,x,0⟩ := by
  have ok := nPartial n x x pos le (Nat.le_refl x)
  have fit : fits (caseN n x).raw (withPay x) (cashLine n x) (move x) = true := rfl
  have raw := (bare ok).1
  change Ledger.review (nBook n x) 3 (some (move x)) = _ at raw
  simp only [Model.review,(nFigures n x).1,fit,↓reduceIte]; exact raw

theorem orderedRepayment (n x r : Nat) (pos : 0 < x) (le : x ≤ n) :
    qualify (withPay x) (priorHistory (terms n) (nBook n x) (repay r)) (nBook n x) (repay r) =
      .reimburse 3 (move x) 2 (whyPay x) := by
  change Model.internal (caseN n x).raw (withPay x) (nBook n x) (repay r) 2 = _
  have tags : ((withPay x).reimbursements.filter (fun d => d.payment == (repay r).id)) =
      [⟨4,3,move x⟩] := rfl
  simp only [Model.internal,tags,preReview n x pos le]
  rfl

theorem payStep (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (rp : 0 < r) :
    step (terms n) (qualify (withPay x)) (nBook n x) (repay r) =
     if r ≤ x then .ok (paidBook n x r) else .error (.recoveryOverrun 4 3 r x) := by
  have allowed : gate (nBook n x) (repay r) = none := rfl
  have raw := (bare (nPartial n x x pos le (Nat.le_refl x))).1
  change Ledger.review (nBook n x) 3 (some (move x)) = _ at raw
  have paid : (repay r).fact = .paid 2 3 2 r := rfl
  have credit : (nBook n x).cost 3 .credited = x := by
    have m : cashLine n x ∈ (nBook n x).entries := by simp [nBook]
    have c := one_credit (nLedger n x pos) m .credited
    exact c.trans ((nFigures n x).2.2.2.2.trans (Nat.min_eq_right le))
  simp only [step,allowed,classify,paid,orderedRepayment n x r pos le,classifyPayment,
    raw,Claim.due,Nat.sub_zero,Nat.ne_of_gt rp,↓reduceIte,pure,Except.pure,bind,
    Except.bind,throw,throwThe,MonadExceptOf.throw]
  by_cases good : r ≤ x
  · simp only [good,Nat.not_lt.mpr good,↓reduceIte]
    have check : checkFlow (nBook n x) ⟨repay r,(nBook n x).remaining,
        .reimbursement 3 (move x) 2 (whyPay x)⟩ = none := by
      have mot : some (whyPay x) ≠ some "" := by
        intro eq
        have f := congrArg (fun t : String => t.data.head?) (Option.some.inj eq)
        change some 'о' = (none : Option Char) at f
        cases f
      simp only [checkFlow,Line.motive,mot,↓reduceIte,show (move x).pool = .credited from rfl,
        credit,show (nBook n x).reimbursed 3 .credited = 0 from rfl,Line.amount,paid,
        Nat.sub_zero,good]
    simp only [show known (terms n) 2 = true from rfl,show known (terms n) 3 = true from rfl,
      show (2 == (3 : Nat)) = false from rfl, bne_self_eq_false,Bool.not_true,Bool.false_or,
      Bool.false_eq_true,↓reduceIte,check]
    rfl
  · simp only [good,Nat.lt_of_not_ge good,↓reduceIte]
    rfl

end Compare.D
