import EqDRefund
import EqDPair
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.PluralObligation (Account)
set_option maxHeartbeats 650000

def priorPost (n x : Nat) :=
  (source (terms n) (stamp opening) cut).post (reference (terms n) 8) (fun _ => none)
    (startN n) {finding := .notAgreed} 3 (stamp (tender x)) ⟨4,1,1,x,.priorSurety 2 2⟩

def postData (n x : Nat) :=
  (priorPost n x).map fun s => (s.account.remaining,s.excess,s.thirdPartyApplied,
    s.incomingPayments, s.thirdSuretyPayments.map fun p =>
      (p.payer,p.forParty,p.time,p.receipt.debt,p.receipt.day,p.receipt.under,p.receipt.amount))

theorem oldPSource (n x : Nat) :
    postData n x = .ok (n-x,x-n,min n x,[],[(4,2,stamp (tender x),7,3,some 2,min n x)]) := by
  let m := (startN n).account.creditable 0 x
  have credit : m = min n x := by
    simp [m,startN,Account.creditable,Account.remaining,Account.start,Account.received,
      Account.claimAmount,Nat.min_comm]
  have old : (startN n).account.remaining = n := by simp [startN,Account.remaining, Account.start, Account.received]
  have h := (startN n).account.conserved 0 x
  change ((startN n).account.post 0 x).remaining + m = _ at h
  change Except.ok (((startN n).account.post 0 x).remaining,0+(x-m),0+m,([] : List Contribution),
      [(4,2,stamp (tender x),7,3,some 2,m)]) = _
  rw [Nat.zero_add,Nat.zero_add,show ((startN n).account.post 0 x).remaining = n-x by omega,
    show x-m = x-n by omega,credit]

theorem pRefund (n x : Nat) (over : n < x) :
    (answerP n x).review 3 .refund = .ok ⟨3,.refund,4,1,x-n,0⟩ := by
  have fit : fits (caseP n x).raw VChecks.p (lineP n x) .refund = true := rfl
  have look : (bookP n x).lookup 3 = some (lineP n x) := rfl
  have holder : (lineP n x).bearer = some 4 := rfl
  have diff : (lineP n x).excess ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt over)
  have ent : entitlement (bookP n x).terms (bookP n x) (lineP n x) .refund = .ok (1,x-n) := by
    simp [entitlement,attribution,show (lineP n x).event.fact = .paid 4 1 2 x from rfl,
      holder,diff,Path.pool,pure,Except.pure,bind,Except.bind]
    exact ⟨rfl,rfl⟩
  have comp : (bookP n x).entries.all (fun l => l.compatible 3 .refund) = true := rfl
  have paid : (bookP n x).reimbursed 3 .excess = 0 := rfl
  change Model.review (caseP n x).raw VChecks.p (bookP n x) 3 .refund = _
  simp only [Model.review,Ledger.review,fit,look,ent,holder,comp,paid,show Path.refund.pool =
    .excess from rfl,pure,Except.pure,bind,Except.bind,↓reduceIte]
  rfl



theorem pPartition (n x : Nat) (positive : 0 < n) (over : n < x) :
    postData n x = .ok (0,x-n,n,[],[(4,2,stamp (tender x),7,3,some 2,n)]) ∧
    (recoveredP n n).balances 3 = .ok ⟨0,n⟩ ∧
    Model.evaluate (caseP n x) = .ok (answerP n x) ∧
    (answerP n x).book.remaining = 0 ∧ (answerP n x).spent = n ∧
    (answerP n x).review 3 .suretyRight = .ok ⟨3,.suretyRight,4,2,n,0⟩ ∧
    (answerP n x).review 3 .refund = .ok ⟨3,.refund,4,1,x-n,0⟩ ∧
    n + (x-n) = x := by
  have le := Nat.le_of_lt over
  have p : 0 < x := by omega
  have got := reviewP n x positive p
  rw [Nat.min_eq_left le] at got
  refine ⟨?_,?_,pSuccess n x p,(pUsed n x).2.1.trans (Nat.sub_eq_zero_of_le le),
    (pUsed n x).1.trans (Nat.min_eq_left le),got,pRefund n x over,by omega⟩
  · rw [oldPSource,Nat.sub_eq_zero_of_le le,Nat.min_eq_left le]
  · have eq := (oldP n n [] 3).2.2.1
    rw [Nat.sub_self] at eq
    exact eq

def simpleD (events : List Row) (day : Nat) :=
  makeFile (terms 100) (stamp opening) ⟨day,10⟩ 8 events
def debtD (x : Nat) : Row := ⟨7,2,⟨2,2⟩,.external ⟨2,1,1,x,.principal⟩⟩
def cashBack : Row := ⟨7,3,⟨3,3⟩,.external ⟨1,2,1,15,.principal⟩⟩
def amountD (events : List Row) (day : Nat) :=
  ((simpleD events day).atTime ⟨day,10⟩ ⟨day,10⟩).map fun r => (r.1.account.remaining,r.1.excess)



theorem z03x7 :
    VChecks.over = [opening,VChecks.e 2 2 (.paid 2 1 2 115)] ∧
    external .principal (VChecks.paid 2 2 115) = some (debtD 115) ∧
    external .principal (VChecks.e 3 3 (.paid 1 2 1 15)) = some cashBack ∧
    ZCases.extra[2]? = some ("Z03","noRefundBooking",VChecks.inp VChecks.over 2) ∧
    amountD [debtD 115] 2 = .ok (0,15) ∧
    (simpleD [debtD 115] 2).internalAt ⟨2,10⟩ ⟨2,10⟩ = .ok (acc 0 0) ∧
    enquire (VChecks.inp VChecks.over 2) 2 .refund = .ok (0,15,.ok ⟨2,.refund,2,1,15,0⟩) ∧
    amountD [debtD 115,cashBack] 3 = .error .wrongReceipt ∧
    Model.evaluate VChecks.back =
      .error (.chronology (.atEvent 2 (VChecks.e 3 3 (.paid 1 2 1 15)) (.wrongPerson .payer 1))) ∧
    amountD [debtD 100] 2 = .ok (0,0) ∧
    enquire (VChecks.inp [opening,VChecks.paid 2 2 100] 2) 2 .refund =
      .ok (0,0,.error .noExcess) := by
  repeat' first | apply And.intro | rfl

theorem rejectPast :
    amountD [debtD 115,cashBack] 2 = .ok (0,15) ∧
    Model.evaluate {VChecks.back with raw := {VChecks.back.raw with asOf := 2}} =
      .error (.chronology (.atEvent 2 (VChecks.e 3 3 (.paid 1 2 1 15)) (.wrongPerson .payer 1))) :=
  ⟨rfl,rfl⟩

end Compare.D
