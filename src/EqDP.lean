import EqDInput
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.Surety (RecoveryFile)
set_option maxHeartbeats 600000
set_option maxRecDepth 3000


def pRules := {VChecks.p with breachD := some 2, breachN := none}
def policy (n : Nat) := VChecks.e 2 1 (.security 2 n false)
def tender (x : Nat) := VChecks.e 3 3 (.paid 4 1 2 x)
def caseP (n x : Nat) : Input := VChecks.inp [opening,policy n,tender x] 3 pRules (terms n)
def pBack (r : Nat) := VChecks.e 4 3 (.paid 2 4 2 r)
def withP (n x r : Nat) : Input := VChecks.inp [opening,policy n,tender x,pBack r] 3
  {pRules with reimbursements := [⟨4,3,.suretyRight⟩]} (terms n)

def loan (n cap : Nat) : RecoveryFile Nat Nat where
  loan := ⟨7,2,1,1,n,[⟨1,n⟩],by simp,[]⟩
  terms := {
    id := 2,debtor := 2,creditor := 1,surety := 4,formation := .writtenAgreement,
    scope := .specified 7,effectiveFrom := 1,totalPaymentLimit := some cap}


def recoveredP (n x : Nat) (refunds : List Obligations.RecipientPayment.AmountOnDay := []) :=
  {loan n n with journal := [⟨7,3,.principal,x,some 2⟩],returnedToSurety := refunds}

theorem oldP (n x : Nat) (rs : List Obligations.RecipientPayment.AmountOnDay) (maturity : Nat) :
    let f := recoveredP n x rs
    f.paid 3 = x ∧ f.unreimbursed 3 = x - Obligations.Security.totalBy rs 3 ∧
    f.balances 3 = .ok ⟨n-x,x-Obligations.Security.totalBy rs 3⟩ ∧
    f.againstDebtor 3 maturity (.originalTerms 0) =
      .ok (duty 2 4 (if maturity ≤ 3 then x-Obligations.Security.totalBy rs 3 else 0)) := by
  have paid : (recoveredP n x rs).paid 3 = x := by change 0+x=x; simp
  have due : (recoveredP n x rs).unreimbursed 3 = x-Obligations.Security.totalBy rs 3 := by
    unfold RecoveryFile.unreimbursed; rw [paid]; rfl
  refine ⟨paid,due,?_,?_⟩
  · change Except.ok (ε := Obligations.Surety.RecoveryIssue)
      (Obligations.Surety.Balances.mk (n-(0+x)+0) ((recoveredP n x rs).unreimbursed 3)) = _
    rw [due,Nat.zero_add,Nat.add_zero]
  · have h := RecoveryFile.principalAgainstDebtor (recoveredP n x rs) 3 maturity rfl rfl
    rw [due] at h
    exact h

def prevP (n : Nat) : History := ⟨terms n,3,[opening,policy n]⟩
def preBook (n : Nat) : Book :=
  ⟨terms n,n,[⟨opening,n,.unchanged⟩,⟨policy n,n,.unchanged⟩]⟩
def preFrame (n : Nat) : Life.Surety.Frame :=
  {opening := some opening,policy := some (policy n)}
def pReport (n : Nat) :=
  Life.Surety.report (prevP n) (facts (prevP n) pRules (preBook n) false) (preFrame n)
def whyP (n : Nat) :=
  s!"M1618/M1632, добровольно по #{2} за {2}, {repr Life.Surety.Cover.retained}, предел {repr (some n)}"

theorem beforeP (n : Nat) :
    Life.Surety.evaluate (prevP n) (facts (prevP n) pRules (preBook n) false) = .ok (pReport n) ∧
    (pReport n).original.covered = some n := by
  have scan : Life.Surety.scan (prevP n).terms [] {} (visible (prevP n)) = .ok (preFrame n) := rfl
  have bal : (preBook n).remaining ≤ (prevP n).terms.principal := Nat.le_refl n
  have used : (preBook n).creditedBy .surety = 0 := rfl
  constructor
  · simp only [Life.Surety.evaluate,Life.Surety.validate,facts,scan,used,pure,Except.pure,bind,
      Except.bind,Option.getD,Nat.zero_add,Nat.not_lt.mpr bal,decide_False,↓reduceIte,
      show (0 > ((Life.Surety.policy (prevP n)).map Life.Surety.Contract.limit).getD 0) = False
        from propext (iff_false_intro (Nat.not_lt_zero _))]
    rfl
  cases n with
  | zero => rfl
  | succ n =>
    change some (min (n+1) (n+1)) = _
    rw [Nat.min_self]

theorem qualifiedP (n x : Nat) :
    qualify pRules (prevP n) (preBook n) (tender x) = .cash 4 (whyP n) := by
  change guarantor (prevP n) pRules (preBook n) 2 x = _
  have con : (pReport n).contract = some ⟨policy n,n,false⟩ := rfl
  have who : side (pReport n) 2 = some (pReport n).original := rfl
  have cov : (pReport n).original.cover.value = some true := rfl
  have avail := (beforeP n).2
  have enough : min x (preBook n).remaining ≤ n := Nat.min_le_right x n
  simp only [guarantor,(beforeP n).1,con,who,cov,avail,Option.any,beq_self_eq_true,
    decide_eq_true enough,Bool.true_and,↓reduceIte]
  rfl

end Compare.D
