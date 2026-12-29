import EqDExcess
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.PluralObligation
open Obligations.PluralObligation.Recourse (betweenTwo)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500

def statutoryTotals (f : Dossier) (endAt := cut) :=
  (f.inside endAt endAt (fun _ n => n)).map fun t =>
    (t.balance.transferred,t.balance.reimbursed,t.balance.withoutStatutoryTransfer,
     t.subrogation,t.compensation)
def modeCash (f : Dossier) (endAt := cut) :=
  (f.atTime endAt endAt).map fun a =>
    (a.2.mode,a.1.account.remaining,a.1.account.attributed 0,a.1.account.attributed 1,
      a.1.thirdPartyApplied,a.1.excess)
def recN (f : Dossier) (endAt := cut) (got := 0) :=
  (f.atTime endAt endAt).map fun a =>
    (Division.equal? 2 f.debt.claim.quantity).map fun div =>
      betweenTwo a.1.account div pair id 1 0 got

theorem partialMinimum :
    modeCash (fileN 4 3) = .ok (.solidary,1,0,3,0,0) ∧
    recN (fileN 4 3) = .ok (some (duty 2 3 1)) ∧
    enquire (caseN 4 3) 3 .equalPair = .ok (1,0,.error .notSoleFull) ∧
    enquire (caseN 4 3) 3 (move 3) = .ok (1,0,.ok ⟨3,move 3,3,2,3,0⟩) ∧
    recN (fileN 4 2) = .ok (some none) ∧
    enquire (caseN 4 2) 3 .equalPair = .ok (2,0,.error .notSoleFull) ∧
    recN (fileN 4 4) = .ok (some (duty 2 3 2)) ∧
    enquire (caseN 4 4) 3 .equalPair = .ok (0,0,.ok ⟨3,.equalPair,3,2,2,0⟩) ∧
    recN (fileN 1 1) = .ok none ∧
    enquire (caseN 1 1) 3 .equalPair = .ok (0,0,.error .indivisible) ∧
    enquire (caseN 1 1) 3 (.agreedShare 1) = .ok (0,0,.ok ⟨3,.agreedShare 1,3,2,0,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem minimalEqual (m x : Nat) (positive : 0 < m) (partialPayment : x < 2*m) (excess : m < x) :
    4 ≤ 2*m ∧ 3 ≤ x := by omega

def moreN (e : Event) :=
  makeFile (terms 2) (stamp opening) cut pact.id
    ([outRow 1] ++ (external .principal e).toList) (some (stamp pact))
def moreZ (e : Event) :=
  VChecks.inp [opening,pact,outlay 1,e] 3 VChecks.p (terms 2)
def nextN := VChecks.e 4 3 (.paid 3 1 2 1)
def nextD := VChecks.e 4 3 (.paid 2 1 2 1)
theorem splitSources :
    modeCash (moreN nextN) = .ok (.solidary,0,0,2,0,0) ∧
    recN (moreN nextN) = .ok (some (duty 2 3 1)) ∧
    statutoryTotals (moreN nextN) = .ok (2,0,0,duty 2 3 2,none) ∧
    enquire (moreZ nextN) 3 .equalPair = .ok (0,0,.error .notSoleFull) ∧
    enquire (moreZ nextN) 4 .equalPair = .ok (0,0,.error .notSoleFull) ∧
    enquire (moreZ nextN) 3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,0⟩) ∧
    enquire (moreZ nextN) 4 (move 1) = .ok (0,0,.ok ⟨4,move 1,3,2,1,0⟩) ∧
    modeCash (moreN nextD) = .ok (.solidary,0,1,1,0,0) ∧
    recN (moreN nextD) = .ok (some none) ∧
    enquire (moreZ nextD) 4 .equalPair = .ok (0,0,.error .notSoleFull) ∧
    modeCash (moreN (outlay 1)) = .ok (.solidary,1,0,1,0,0) ∧
    Model.evaluate (moreZ (outlay 1)) =
      .error (.chronology (.atEvent 3 (outlay 1) .duplicateDelivery)) := by
  repeat' first | apply And.intro | rfl

def paysSelf := VChecks.e 3 3 (.paid 3 1 3 1)
def asSelf := VChecks.inp [opening,pact,paysSelf] 3 VChecks.p (terms 1)
def excepted (rule : InternalRule Nat) :=
  let f := fileN 2 2
  {f with internalTerms := some {
     ref := f.agreement.ref,effective := stamp pact,provedOn := stamp pact,
     rule := rule}}
theorem lostAttribution :
    external .principal paysSelf = external .principal (outlay 1) ∧ paysSelf ≠ outlay 1 ∧
    statutoryTotals (fileN 1 1) = .ok (1,0,0,duty 2 3 1,none) ∧
    statutoryTotals (fileN 1 1 [] (.third 2)) = .ok (0,0,0,none,none) ∧
    modeCash (fileN 1 1 [] (.third 2)) = .ok (.solidary,0,0,1,1,0) ∧
    enquire asSelf 3 (move 1) = .ok (0,0,.error .outsideScope) ∧
    enquire (caseN 1 1) 3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,0⟩) ∧
    enquire (caseN 1 1) 3 (move 0) = .ok (0,0,.ok ⟨3,move 0,3,2,0,0⟩) ∧
    enquire (caseN 1 1) 3 (move 2) = .ok (0,0,.error .aboveCost) := by
  refine ⟨rfl,by decide,?_⟩
  repeat' first | apply And.intro | rfl

theorem exceptionalAgreement :
    statutoryTotals (excepted .excludedByAgreement) = .ok (0,0,2,none,none) ∧
    statutoryTotals (excepted .excludedByNature) = .ok (0,0,2,none,none) ∧
    statutoryTotals (excepted (.compensate 1 1 2)) = .ok (0,0,0,none,duty 2 3 1) ∧
    statutoryTotals (excepted (.compensate 1 1 3)) = .error .internalAccount ∧
    enquire (caseN 2 2) 3 (.agreedSubstitute 1) = .ok (0,0,.error .outsideScope) ∧
    (Model.evaluate (caseN 2 2)).map (fun a => Ledger.review a.book 3 (some (.agreedSubstitute 1))) =
      .ok (.ok ⟨3,.agreedSubstitute 1,3,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

def opposite := VChecks.e 3 3 (.paid 2 1 2 2)
def reverseN := makeFile (terms 2) (stamp opening) cut pact.id
  (external .principal opposite).toList (some (stamp pact))
theorem twoDirections :
    ((reverseN.atTime cut cut).map (fun a => betweenTwo a.1.account (Division.equal 2 1) pair id 0 1 0)) =
      .ok (duty 3 2 1) ∧
    enquire (VChecks.inp [opening,pact,opposite] 3 VChecks.p (terms 2)) 3 .equalPair =
      .ok (0,0,.ok ⟨3,.equalPair,2,3,1,0⟩) ∧
    (Recourse.effectiveSetoff (startN 2).account 0 2).2 = 0 ∧
    betweenTwo (Recourse.effectiveSetoff (startN 2).account 0 2).1
       (Division.equal 2 1) pair id 0 1 0 = duty 3 2 1 ∧
    enquire (VChecks.inp [opening,pact,VChecks.e 3 3 (.offsetApplied 2 2)] 3 VChecks.p (terms 2))
      3 .equalPair = .ok (0,0,.ok ⟨3,.equalPair,2,3,1,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem repaymentChecks :
    statutoryTotals (fileN 7 5 [repay 2]) = .ok (5,2,0,duty 2 3 3,none) ∧
    enquire (withN 7 5 2) 3 (move 5) = .ok (2,0,.ok ⟨3,move 5,3,2,5,2⟩) ∧
    (fileN 7 5 [repay 2]).internalAt ⟨3,3⟩ ⟨3,3⟩ = .ok (acc 5 0) ∧
    (fileN 7 5 [repay 2]).internalAt ⟨3,2⟩ ⟨3,2⟩ = .ok (acc 0 0) ∧
    statutoryTotals (fileN 7 5 [repay 5]) = .ok (5,5,0,none,none) ∧
    enquire (withN 7 5 5) 3 (move 5) = .ok (2,0,.ok ⟨3,move 5,3,2,5,5⟩) ∧
    statutoryTotals (fileN 7 5 [repay 6]) = .error .internalAccount ∧
    Model.evaluate (withN 7 5 6) = .error (.money (.recoveryOverrun 4 3 6 5)) ∧
    enquire (withN 2 2 1) 3 .equalPair = .ok (0,0,.error .incompatible) ∧
    enquire (withN 2 2 1) 3 (.incomingRight 2 true) = .ok (0,0,.error .incompatible) ∧
    recN (fileN 2 2) cut 1 = .ok (some none) ∧
    enquire (paidN 2 2 1 .equalPair) 3 .equalPair = .ok (0,0,.ok ⟨3,.equalPair,3,2,1,1⟩) ∧
    enquire (paidN 2 2 1 .equalPair) 3 (move 2) = .ok (0,0,.error .incompatible) := by
  repeat' first | apply And.intro | rfl

end Compare.D
