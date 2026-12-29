import EqDInput
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 450000
set_option maxRecDepth 3000



def memo (n x : Nat) : String :=
  let b := Book.mk (terms n) n [⟨opening,n,.unchanged⟩,⟨pact,n,.unchanged⟩]
  match qualify VChecks.p ⟨terms n,3,[opening,pact]⟩ b (outlay x) with
  | .cash _ why => why
  | _ => ""
def cashLine (n x : Nat) : Line :=
  ⟨outlay x,n,.cash .incoming 3 (memo n x)⟩

def nBook (n x : Nat) : Book :=
  ⟨terms n,n - (x + 0),[⟨opening,n,.unchanged⟩,⟨pact,n,.unchanged⟩,cashLine n x]⟩
def nFrame (x : Nat) : Life.Surety.Frame :=
  {opening := some opening, agreement := some pact, payments := [outlay x]}

theorem nLedger (n x : Nat) (pos : 0 < x) :
    Ledger.evaluate (caseN n x).raw (ledger (caseN n x).raw VChecks.p) = .ok (nBook n x) := by
  cases x with
  | zero => omega
  | succ x => rfl

theorem nValidate (n x : Nat) :
    Life.Surety.validate (caseN n x).raw (facts (caseN n x).raw VChecks.p (nBook n x) true) =
      .ok (nFrame x) := by
  have scan : Life.Surety.scan (caseN n x).raw.terms [] {} (visible (caseN n x).raw) =
      .ok (nFrame x) := rfl
  have bal : (nBook n x).remaining ≤ (caseN n x).raw.terms.principal := Nat.sub_le _ _
  have used : (nBook n x).creditedBy .surety = 0 := rfl
  simp only [Life.Surety.validate,facts,scan,used,pure,Except.pure,bind,Except.bind,
    show (0 + (nBook n x).remaining > (caseN n x).raw.terms.principal) ↔ False by
      simp [Nat.not_lt.mpr bal],
    Nat.not_lt.mpr bal]
  simp only [Option.getD, Nat.zero_add, Nat.not_lt.mpr bal, decide_False, ↓reduceIte]
  rfl

def nAnswer (n x : Nat) : Answer :=
  let h := (caseN n x).raw
  ⟨h,VChecks.p,nBook n x,Life.Surety.report h (facts h VChecks.p (nBook n x) true)
    (nFrame x),none⟩

theorem nSuccess (n x : Nat) (pos : 0 < x) :
    Model.evaluate (caseN n x) = .ok (nAnswer n x) := by
  apply (graph _ _).mpr
  refine ⟨rfl,rfl,rfl,rfl,rfl,nLedger n x pos,?_,rfl⟩
  change Life.Surety.evaluate (caseN n x).raw (facts (caseN n x).raw VChecks.p (nBook n x) true) = _
  unfold Life.Surety.evaluate
  rw [nValidate]; rfl

theorem nFigures (n x : Nat) :
    (nBook n x).lookup 3 = some (cashLine n x) ∧
    (nBook n x).remaining = n-x ∧
    (nBook n x).credited = min n x ∧
    (nBook n x).excess = x-n ∧
    (cashLine n x).credited = min n x := by
  refine ⟨rfl,rfl,?_,?_,rfl⟩
  all_goals simp [Book.credited,Book.excess,nBook,total,cashLine,Line.credited,Line.excess,Line.received,Line.cash,Line.offset,Line.amount,outlay,VChecks.e]

theorem reviewN (n x : Nat) (p : Path) (fit : fits (caseN n x).raw VChecks.p (cashLine n x) p = true)
    (d m : Nat) (award : entitlement (terms n) (nBook n x) (cashLine n x) p = .ok (d,m)) :
    (nAnswer n x).review 3 p = .ok ⟨3,p,3,d,m,0⟩ := by
  change Model.review (caseN n x).raw VChecks.p (nBook n x) 3 p = _
  have look := (nFigures n x).1
  have funds : (cashLine n x).bearer = some 3 := rfl
  have same : (nBook n x).terms = terms n := rfl
  have compat : (nBook n x).entries.all (fun l => l.compatible 3 p) = true := rfl
  have nonePaid : (nBook n x).reimbursed 3 p.pool = 0 := rfl
  simp [Model.review,Ledger.review,look,fit,funds,same,award,compat,nonePaid,
    pure,Except.pure,bind,Except.bind]

theorem nPartial (n x part : Nat) (pos : 0 < x) (le : x ≤ n) (bound : part ≤ x) :
    (nAnswer n x).review 3 (.incomingRight part false) =
      .ok ⟨3,.incomingRight part false,3,2,part,0⟩ := by
  apply reviewN n x (.incomingRight part false) rfl
  have credit := (nFigures n x).2.2.2.2.trans (Nat.min_eq_right le)
  simp [entitlement,attribution,credit,Path.pool,show (cashLine n x).bearer = some 3 from rfl,
    show (cashLine n x).event.fact = .paid 3 1 2 x from rfl,terms,VChecks.t,Nat.ne_of_gt pos,
    Nat.not_lt.mpr bound,pure,Except.pure,bind,Except.bind]

end Compare.D
