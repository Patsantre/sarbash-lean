import EqDP
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

def lineP (n x : Nat) : Line := ⟨tender x,n,.cash .surety 4 (whyP n)⟩
def bookP (n x : Nat) := (preBook n).post (tender x) (.cash .surety 4 (whyP n))
def frameP (n x : Nat) := { preFrame n with payments := [tender x] }
def answerP (n x : Nat) : Answer :=
  let h := (caseP n x).raw
  ⟨h,pRules,bookP n x,Life.Surety.report h
    (facts h pRules (bookP n x) true) (frameP n x),none⟩

theorem postP (n x : Nat) (pos : 0 < x) :
    step (terms n) (qualify pRules) (preBook n) (tender x) = .ok (bookP n x) := by
  have motive : some (whyP n) ≠ some "" := by
    intro h
    have diff := congrArg (fun t : String => t.data.head?) (Option.some.inj h)
    change some 'M' = (none : Option Char) at diff
    cases diff
  have check : checkFlow (preBook n) (lineP n x) = none := by
    simp only [checkFlow,lineP,Line.motive,motive,↓reduceIte]
  have flow : classify (terms n) (qualify pRules) (preBook n) (tender x) =
      .ok (.cash .surety 4 (whyP n)) := by
    have pre : priorHistory (terms n) (preBook n) (tender x) = prevP n := rfl
    simp only [classify,show (tender x).fact = .paid 4 1 2 x from rfl,
      pre,qualifiedP,classifyPayment,Nat.ne_of_gt pos,↓reduceIte]
    rfl
  unfold step
  rw [show gate (preBook n) (tender x) = none from rfl,flow]
  change (match checkFlow (preBook n) (lineP n x) with
          | some err => Except.error err | none => Except.ok (bookP n x)) = _
  rw [check]

theorem pLedger (n x : Nat) (pos : 0 < x) :
    Ledger.evaluate (caseP n x).raw (ledger (caseP n x).raw pRules) = .ok (bookP n x) := by
  change run (terms n) (qualify pRules) (preBook n) [tender x] = _
  rw [run,postP n x pos]; rfl

theorem pUsed (n x : Nat) :
    (bookP n x).creditedBy .surety = min n x ∧ (bookP n x).remaining = n-x ∧
    (bookP n x).excess = x-n := by
  refine ⟨?_,rfl,?_⟩
  all_goals simp [Book.creditedBy,Line.creditedBy,Book.excess,bookP,Book.post,preBook,
    total,Line.credited,Line.excess,Line.received,Line.cash,Line.offset,Line.amount,tender,VChecks.e]

theorem pValidate (n x : Nat) :
    Life.Surety.validate (caseP n x).raw (facts (caseP n x).raw pRules (bookP n x) true) =
      .ok (frameP n x) := by
  have scan : Life.Surety.scan (caseP n x).raw.terms [] {} (visible (caseP n x).raw) =
      .ok (frameP n x) := rfl
  have bal : (bookP n x).remaining ≤ (caseP n x).raw.terms.principal := Nat.sub_le n x
  have cap : min n x ≤ ((Life.Surety.policy (caseP n x).raw).map Life.Surety.Contract.limit).getD 0 :=
    Nat.min_le_left n x
  have cash : min n x ≤ Life.Surety.facePaid (caseP n x).raw.terms (frameP n x).payments := by
    change min n x ≤ 0+x; omega
  have budget : min n x + (bookP n x).remaining ≤ (caseP n x).raw.terms.principal := by
    change min n x + (n-x) ≤ n; omega
  simp only [Life.Surety.validate,facts,scan,(pUsed n x).1,pure,Except.pure,bind,Except.bind,
    Option.getD_some,Nat.not_lt.mpr bal,Nat.not_lt.mpr cash,Nat.not_lt.mpr cap,
    Nat.not_lt.mpr budget,decide_False,↓reduceIte]
  rfl

theorem pSuccess (n x : Nat) (pos : 0 < x) :
    Model.evaluate (caseP n x) = .ok (answerP n x) := by
  apply (graph _ _).mpr
  refine ⟨rfl,rfl,rfl,rfl,rfl,pLedger n x pos,?_,rfl⟩
  change Life.Surety.evaluate (caseP n x).raw (facts (caseP n x).raw pRules (bookP n x) true) = _
  unfold Life.Surety.evaluate
  rw [pValidate]; rfl

theorem reviewP (n x : Nat) (pn : 0 < n) (pos : 0 < x) :
    (answerP n x).review 3 .suretyRight = .ok ⟨3,.suretyRight,4,2,min n x,0⟩ := by
  have fit : fits (caseP n x).raw pRules (lineP n x) .suretyRight = true := rfl
  have look : (bookP n x).lookup 3 = some (lineP n x) := rfl
  have holder : (lineP n x).bearer = some 4 := rfl
  have haveCredit : (lineP n x).credited ≠ 0 := by change min n x ≠ 0; omega
  have ent : entitlement (bookP n x).terms (bookP n x) (lineP n x) .suretyRight = .ok (2,min n x) := by
    simp [entitlement,attribution,show (lineP n x).event.fact = .paid 4 1 2 x from rfl,
      holder,haveCredit,Path.pool,show (bookP n x).terms.surety = 4 from rfl,
      pure,Except.pure,bind,Except.bind]
    rfl
  have comp : (bookP n x).entries.all (fun l => l.compatible 3 .suretyRight) = true := rfl
  have paid : (bookP n x).reimbursed 3 .credited = 0 := rfl
  change Model.review (caseP n x).raw pRules (bookP n x) 3 .suretyRight = _
  simp only [Model.review,Ledger.review,fit,look,ent,holder,comp,paid,show Path.suretyRight.pool =
    .credited from rfl, pure,Except.pure,bind,Except.bind,↓reduceIte]
  rfl

theorem subrogationP (n x day : Nat) (pos : 0 < x) (le : x ≤ n) (mature : day ≤ 3) :
    let f := recoveredP n x
    Model.evaluate (caseP n x) = .ok (answerP n x) ∧
    (answerP n x).review 3 .suretyRight = .ok ⟨3,.suretyRight,4,2,x,0⟩ ∧
    (answerP n x).spent = x ∧ (answerP n x).book.remaining = n-x ∧
    f.balances 3 = .ok ⟨(answerP n x).book.remaining,x⟩ ∧
    f.againstDebtor 3 day (.originalTerms 0) = .ok (duty 2 4 x) ∧
    (answerP n x).book.remaining + x = n := by
  have h := oldP n x [] day
  have whenDue := h.2.2.2
  rw [if_pos mature] at whenDue
  have checked := reviewP n x (by omega) pos
  rw [Nat.min_eq_right le] at checked
  exact ⟨pSuccess n x pos,checked,(pUsed n x).1.trans (Nat.min_eq_right le),
    (pUsed n x).2.1,h.2.2.1,whenDue,Nat.sub_add_cancel le⟩

end Compare.D
