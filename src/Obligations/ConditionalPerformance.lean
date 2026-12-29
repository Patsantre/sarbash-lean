import Obligations.PerformanceTerm
import Obligations.InterestForUse



namespace Obligations.ConditionalPerformance
open PerformanceTerm UnilateralExercise

inductive Condition where
  | occurrence (fact : Trigger)


  | omission (lastDay : Nat) (action : Trigger) (recordsCompleteThrough : Option Nat)

inductive Status where
  | waiting | failed | evidenceMissing | met (onDay : Nat)
  deriving DecidableEq

def Condition.status (c : Condition) (asOf : Nat) : Status :=
  match c with
  | .occurrence fact =>
    match fact.dateAsOf asOf with
    | some day => .met day
    | none =>
      if fact.ruling.any (fun r => r.availableOn ≤ asOf && r.recognizedOccurrence.isNone)
      then .failed else .waiting
  | .omission last action complete =>
    if (action.dateAsOf asOf).any (· ≤ last) then .failed
    else if asOf < last then .waiting
    else if complete.any (last ≤ ·) then .met last else .evidenceMissing




structure AbsenceFinding where
  availableOn : Nat
  coversThrough : Nat
  historical : coversThrough ≤ availableOn



def omissionAt (last : Nat) (action : Trigger) (findings : List AbsenceFinding)
    (day : Nat) : Condition :=
  let complete := findings.any fun f => f.availableOn ≤ day && last ≤ f.coversThrough
  .omission last action (if complete then some last else none)

inductive Issue where
  | conditionFailed | evidenceMissing
  deriving DecidableEq




def schedule (c : Condition) (time : Allowance) (cal : Calendar) (asOf : Nat) :
    Except Issue Schedule :=
  match c.status asOf with
  | .met day => .ok (.determined (time.window cal day))
  | .evidenceMissing => .error .evidenceMissing
  | .failed => .error .conditionFailed
  | .waiting => .ok .awaitingEvent




def exerciseDay {Party Act : Type} (c : Condition) (a : Agreement Party Act)
    (notice : Notice a) (asOf : Nat) : Except Issue (Option Nat) := do
  let status := c.status asOf
  if status = .evidenceMissing then throw .evidenceMissing
  let .met triggerDay := status | return none
  let some received := notice.delivery.day | return none
  let some effective := a.effectiveDay notice | return none
  return if triggerDay ≤ received ∧ effective ≤ asOf then some effective else none




def skipPeriod (period namedPeriod advanceDays : Nat) (notice : Delivery) (asOf : Nat) : Bool :=
  period = namedPeriod && notice.day.any (fun d => d ≤ asOf && d + advanceDays ≤ period)



structure PurchaseRight (Party Asset : Type) where
  holder : Party
  seller : Party
  stake : Asset
  price : Nat
  deriving DecidableEq

def availablePurchase {Party Asset : Type} (right : PurchaseRight Party Asset)
    (vote : Condition) (asOf : Nat) : Except Issue (Option (PurchaseRight Party Asset)) :=
  match vote.status asOf with
  | .met _ => .ok (some right)
  | .evidenceMissing => .error .evidenceMissing
  | _ => .ok none




structure RateReview where
  originalLoanBps : Nat
  originalIndexBps : Nat
  positiveIndex : 0 < originalIndexBps
  revisedIndexBps : Nat
  change : Trigger

def RateReview.rateAt (r : RateReview) (day assessedThrough : Nat) : CurrencyClause.Nominal :=
  if !(r.change.dateAsOf assessedThrough).any (· ≤ day) || r.originalIndexBps ≤ r.revisedIndexBps
  then .whole r.originalLoanBps
  else .reduced (r.originalLoanBps * r.revisedIndexBps) r.originalIndexBps r.positiveIndex

def RateReview.interest (r : RateReview) (principal fromExclusive throughDay : Nat)
    (year : Nat → InterestForUse.Year) :=
  InterestForUse.accrueDays fromExclusive throughDay fun day => do
    return InterestForUse.dailyAmountAtRate principal (r.rateAt day throughDay) (year day)

inductive SecuredLoan where
  | consumer | nonbusinessMortgage | other
  deriving DecidableEq



def accelerationByPriceDrop (kind : SecuredLoan) (individualPledgor otherwiseValid : Bool)
    (drop : Trigger) (asOf : Nat) : Bool :=
  otherwiseValid && !(individualPledgor && kind != .other) && (drop.dateAsOf asOf).isSome



structure Concert (Party : Type) where
  organizer : Party
  musician : Party
  fee : Nat
  bonus : Nat

def Concert.compellable {Party : Type} (c : Concert Party) (feePaid : Nat) :
    Option (Obligation Party Nat) :=
  Money.paymentDuty c.organizer c.musician id (c.fee - feePaid)



def Concert.bonusWithBasis {Party : Type} (c : Concert Party) (liked : Bool) (paidAsBonus : Nat) : Nat :=
  if liked then min paidAsBonus c.bonus else 0

end Obligations.ConditionalPerformance
