import EqDSurety
import EqDNoRefund
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.Surety (ConsecutivePayments PaymentNotice Remedy RefundAccount Collection splitPayment)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000



theorem splitBoundary (cash A B : Nat) (mono : B ≤ A) :
    let p := splitPayment cash A B
    p.creditedFromSurety + p.excess = cash ∧ p.repeated ≤ p.excess ∧
    p.excess - p.repeated = cash - A ∧ (p.repeated = p.excess ↔ cash ≤ A) := by
  simp only [splitPayment]; omega

theorem repeatConditions {p : ConsecutivePayments Nat Nat} {notice : PaymentNotice}
    {day : Nat} {choice : Remedy} {a : RefundAccount Nat}
    (ok : p.elect notice day choice = .ok a) :
    p.suretyPayment.day ≤ day ∧ notice.awareness p.debtorPayment.day p.suretyPayment.day = .uninformed ∧
    ∃ s, p.post = .ok s ∧ 0 < s.repeated ∧ a.choice = choice ∧ a.repeated = s.repeated ∧
      a.creditor = s.file.loan.creditor ∧ a.surety = s.file.terms.surety ∧
      a.debtor = s.file.loan.debtor ∧ a.collectedBySurety = 0 ∧ a.recoveredByDebtor = 0 ∧
      a.lastPaymentOn = day := by
  cases h : p.post with
  | error e =>
    simp [ConsecutivePayments.elect,h,Except.mapError,pure,Except.pure,bind,Except.bind,
      throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> contradiction
  | ok s =>
    simp only [ConsecutivePayments.elect,h,Except.mapError,pure,Except.pure,bind,Except.bind,
      throw,throwThe,MonadExceptOf.throw] at ok
    repeat' first | contradiction | split at ok
    rename_i time rep unaware
    cases Except.ok.inj ok
    exact ⟨Nat.le_of_not_gt time,by simpa using unaware,s,rfl,Nat.pos_of_ne_zero rep,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem oneRemedy (a : RefundAccount Nat) :
    a.collectedBySurety + a.outstanding .creditorToSurety + a.outstanding .debtorToSurety =
      a.repeated ∧
    a.recoveredByDebtor + a.outstanding .creditorToDebtor ≤ a.collectedBySurety ∧
    (a.outstanding .creditorToSurety = 0 ∨ a.outstanding .debtorToSurety = 0) ∧
    (a.choice = .recourseAgainstDebtor →
      a.recoveredByDebtor + a.outstanding .creditorToDebtor = a.collectedBySurety) := by
  obtain ⟨h,k⟩ := Obligations.Surety.noDoubleRecovery a
  refine ⟨h,k,?_,Obligations.Surety.debtorRefundTracksRecourse a⟩
  cases e : a.choice <;> simp [RefundAccount.outstanding,e]

def unaware : PaymentNotice := {suretyKnownToDebtor := true}
def pairOld (n cap cashD cashP : Nat) : ConsecutivePayments Nat Nat :=
  ⟨loan n cap,⟨3,cashD⟩,⟨4,cashP⟩,by exact Nat.le_succ 3,{},.unsecuredFirst⟩
def pairZ (n cap cashD cashP : Nat) : Input :=
  VChecks.inp [opening,policy cap,VChecks.e 3 3 (.paid 2 1 2 cashD),
    VChecks.e 4 4 (.paid 4 1 2 cashP)] 4 pRules (terms n)
def remedy (choice : Remedy) (p := pairOld 1 1 1 1) :=
  p.elect unaware 4 choice
def collect (choice : Remedy) (c : Collection) (amount : Nat) :=
  (remedy choice).bind fun a => a.collect c 5 amount

theorem repeatOne :
    (pairOld 1 1 1 1).post.map (·.toPaymentSplit) = .ok ⟨0,1,1⟩ ∧
    (remedy .refundFromCreditor).map (·.claim .creditorToSurety) = .ok (duty 1 4 1) ∧
    (remedy .recourseAgainstDebtor).map (·.claim .debtorToSurety) = .ok (duty 2 4 1) ∧
    (remedy .recourseAgainstDebtor).map (·.claim .creditorToDebtor) = .ok none ∧
    (collect .recourseAgainstDebtor .debtorToSurety 1).map (·.claim .creditorToDebtor) = .ok (duty 1 2 1) ∧
    (collect .refundFromCreditor .creditorToSurety 1).map (·.outstanding .creditorToSurety) = .ok 0 ∧
    (collect .recourseAgainstDebtor .creditorToSurety 1).map (·.repeated) = .error .exceedsClaim ∧
    enquire (pairZ 1 1 1 1) 4 .refund = .ok (0,1,.ok ⟨4,.refund,4,1,1,0⟩) ∧
    enquire (pairZ 1 1 1 1) 4 .repeatRegress = .ok (0,1,.error .outsideScope) ∧
    (Model.evaluate (pairZ 1 1 1 1)).map (fun a => Ledger.review a.book 4 (some .repeatRegress)) =
      .ok (.ok ⟨4,.repeatRegress,4,2,1,0⟩) ∧
    enquire (pairZ 1 1 1 1) 4 .suretyRight = .ok (0,1,.error .noExpense) := by
  repeat' first | apply And.intro | rfl

theorem knowledgeMatters :
    ((pairOld 1 1 1 1).elect {unaware with suretyAlreadyKnew := true} 4
      .recourseAgainstDebtor).map (·.repeated) = .error (.assessOrdinaryRestitution .knewIndependently) ∧
    ((pairOld 1 1 1 1).elect {unaware with delivery := .received 4,beforeOnSameDay := true} 4
      .refundFromCreditor).map (·.repeated) = .error (.assessOrdinaryRestitution .informedBeforePaying) ∧
    ((pairOld 1 1 1 1).elect {unaware with delivery := .received 4,beforeOnSameDay := false} 4
      .refundFromCreditor).map (·.repeated) = .ok 1 ∧
    ((pairOld 1 1 1 1).elect unaware 3 .refundFromCreditor).map (·.repeated) = .error .paymentNotYetMade ∧
    (pairOld 2 2 1 1).post.map (·.toPaymentSplit) = .ok ⟨1,0,0⟩ ∧
    (remedy .refundFromCreditor (pairOld 2 2 1 1)).map (·.repeated) = .error .nothingRepeated ∧
    enquire (pairZ 2 2 1 1) 4 .refund = .ok (0,0,.error .noExcess) ∧
    enquire (pairZ 2 2 1 1) 4 .suretyRight = .ok (0,0,.ok ⟨4,.suretyRight,4,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem cappedRepeat :
    (pairOld 100 50 60 70).post.map (·.toPaymentSplit) = .ok ⟨40,30,10⟩ ∧
    (pairOld 100 50 60 70).post.map (fun s => s.file.balances 4) =
      .ok (.ok ⟨0,40⟩) ∧
    (remedy .refundFromCreditor (pairOld 100 50 60 70)).map (·.claim .creditorToSurety) =
      .ok (duty 1 4 10) ∧
    enquire (pairZ 100 50 60 70) 4 .suretyRight = .ok (0,30,.ok ⟨4,.suretyRight,4,2,40,0⟩) ∧
    enquire (pairZ 100 50 60 70) 4 .refund = .ok (0,30,.ok ⟨4,.refund,4,1,30,0⟩) ∧
    enquire (pairZ 100 50 60 70) 4 .repeatRegress = .ok (0,30,.error .outsideScope) := by
  repeat' first | apply And.intro | rfl

end Compare.D
