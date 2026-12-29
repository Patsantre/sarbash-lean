import EqDControls
import Obligations.AssumedSecurity
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.Surety (RecoveryFile)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def postedP : Dossier :=
  makeFile (terms 5) (stamp opening) cut 8
    (external (.priorSurety 2 2) (tender 3)).toList
def securityP : SecurityFile Nat Nat :=
  {ref := postedP.agreement.ref,id := 2,provider := 4,asset := none,
   instrument := {securedId := 7,method := .surety,effective := true,principalLimit := some 5},
   validFrom := stamp (policy 5)}
def asGuarantor :=
  makeFile (terms 5) (stamp opening) cut 2
    (external (.surety 2) (outlay 3)).toList (some ⟨1,2⟩) .assumptionOrSurety

theorem directionP :
    postedP.suretyPrincipal (loan 5 5).terms cut cut = .ok none ∧
    postedP.thirdSurety securityP (loan 5 5).terms 0 cut cut = .ok (duty 4 1 2) ∧
    asGuarantor.suretyPrincipal {(loan 5 5).terms with surety := 3} cut cut = .ok (duty 3 1 2) ∧
    asGuarantor.suretyPrincipal (loan 5 5).terms cut cut = .error .scope ∧
    modeCash postedP = .ok (.originalOnly,2,3,0,3,0) ∧
    statutoryTotals postedP = .ok (0,0,0,none,none) ∧
    (recoveredP 5 3).againstDebtor 3 3 (.originalTerms 0) = .ok (duty 2 4 3) ∧
    (recoveredP 5 3).againstDebtor 3 4 (.originalTerms 0) = .ok none ∧
    (recoveredP 5 3).balances 3 = .ok ⟨2,3⟩ ∧
    (recoveredP 5 3).againstDebtor 3 3 (.originalTerms 2) = .ok (duty 2 4 5) ∧
    (recoveredP 5 3).againstDebtor 3 3 (.originalTerms 0) 0 (.special 1) = .ok (duty 2 4 1) ∧
    enquire (caseP 5 3) 3 .suretyRight = .ok (2,0,.ok ⟨3,.suretyRight,4,2,3,0⟩) := by
  repeat' first | apply And.intro | rfl

def pRepaid (r : Nat) := recoveredP 5 3 [⟨3,r⟩]
def wrongP := VChecks.inp [opening,policy 5,tender 3,VChecks.e 4 3 (.paid 3 4 3 1)] 3
  {pRules with reimbursements := [⟨4,3,.suretyRight⟩]} (terms 5)

theorem paybackP :
    (pRepaid 2).balances 3 = .ok ⟨2,1⟩ ∧
    (pRepaid 2).againstDebtor 3 3 (.originalTerms 0) = .ok (duty 2 4 1) ∧
    enquire (withP 5 3 2) 3 .suretyRight = .ok (2,0,.ok ⟨3,.suretyRight,4,2,3,2⟩) ∧
    (Model.evaluate (withP 5 3 2)).map (·.spent) = .ok 3 ∧
    (pRepaid 4).againstDebtor 3 3 (.originalTerms 0) = .ok none ∧
    Model.evaluate (withP 5 3 4) = .error (.money (.recoveryOverrun 4 3 4 3)) ∧
    Model.evaluate wrongP = .error (.money (.wrongPersons 4)) ∧
    enquire (caseP 1 2) 3 .refund = .ok (0,1,.ok ⟨3,.refund,4,1,1,0⟩) ∧
    enquire (caseP 1 2) 3 .suretyRight = .ok (0,1,.ok ⟨3,.suretyRight,4,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

def missingCoverage := VChecks.inp [opening,policy 1,tender 2] 3 pRules (terms 2)
def disputeP (told : Bool) :=
  let ob : Obligations.Surety.ObjectionNotice := {
    demandOn := 1, lastOpportunity := 2, ordered := by decide, objectionKnownFrom := 1,
    joinedToCase := if told then .received 1 else .undelivered }
  Obligations.Surety.transferredClaim (recoveredP 5 3)
    (Obligations.Surety.loanDebt (loan 5 5).loan .binding {} 2 []) 2 3 [⟨.expiredLimitation,ob⟩]

theorem outsideP :
    (match Model.evaluate missingCoverage with
     | .error (.money (.unknown 3 _)) => true
     | _ => false) = true ∧
    disputeP true = .ok (duty 2 4 3) ∧ disputeP false = .ok none ∧
    (recoveredP 5 3).paid 2 = 0 ∧
    (recoveredP 5 3).againstDebtor 2 2 (.originalTerms 0) = .ok none ∧
    (recoveredP 5 3).handover 3 0 0 true =
      .ok (some ⟨1,4,.perform (.provideDocuments 7 3)⟩,some ⟨1,4,.perform (.handOverSecurityRights 7 3)⟩) := by
  repeat' first | apply And.intro | rfl

def returnedK := VChecks.inp ((pairZ 1 1 1 1).raw.events ++ [VChecks.e 5 5 (.paid 1 4 1 1)]) 5
  {pRules with reimbursements := [⟨5,4,.refund⟩]} (terms 1)
theorem actualReturn :
    (collect .refundFromCreditor .creditorToSurety 1).map
      (fun a => (a.collectedBySurety,a.lastPaymentOn,a.outstanding .creditorToSurety)) = .ok (1,5,0) ∧
    ((collect .refundFromCreditor .creditorToSurety 1).bind
      (fun a => a.collect .creditorToSurety 6 1)).map (·.collectedBySurety) = .error .exceedsClaim ∧
    Model.evaluate returnedK =
      .error (.chronology (.atEvent 4 (VChecks.e 5 5 (.paid 1 4 1 1)) (.wrongPerson .payer 1))) := by
  repeat' first | apply And.intro | rfl

end Compare.D
