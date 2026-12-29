import Obligations.PerformanceTerm
import Obligations.SaleLifecycle
import Obligations.SubstitutePerformance





namespace Obligations.TimingOfSale
open PerformanceTerm ProperPerformance PaymentAllocation SubstitutePerformance

inductive Source315 where
  | law
  | otherLegalAct
  | terms
  | nature

inductive CommercialPermission where
  | fromSource (source : Source315)
  | custom



inductive EarlyPolicy where
  | ordinary (restriction : Option Source315)
  | betweenBusinesses (permission : Option CommercialPermission)

def EarlyPolicy.permits : EarlyPolicy → Bool
  | .ordinary restriction => restriction.isNone
  | .betweenBusinesses permission => permission.isSome

inductive TenderTiming where
  | permittedEarly
  | earlyWithoutRight
  | withinPeriod
  | afterDeadline
  deriving DecidableEq

def classify (w : Window) (policy : EarlyPolicy) (day : Nat) : TenderTiming :=
  if day < w.first then
    if policy.permits then .permittedEarly else .earlyWithoutRight
  else if w.last < day then .afterDeadline else .withinPeriod

theorem anywhereInPeriod (w : Window) (p : EarlyPolicy) (day : Nat)
    (begun : w.first ≤ day) (inTime : day ≤ w.last) :
    classify w p day = .withinPeriod := by simp [classify, Nat.not_lt_of_ge begun, Nat.not_lt_of_ge inTime]




def earlyHistory (day : Nat) (lawfullyAccepted : Bool) : PerformanceHistory :=
  if lawfullyAccepted then .fulfilled ⟨day, true⟩ else .pending

def deliveryCaseFromTerm (s : Sale Party Item) (term : Term) (cal : Calendar) (day : Nat)
    (history : PerformanceHistory) (facts : SeveralDebtors.ClaimFacts)
    (exceptions : PerformanceInKind.ExceptionSource → Prop) (penaltyRequested : Prop) :=
  match term.schedule cal day with
  | .determined period => some (s.deliveryCase period.last day history facts exceptions penaltyRequested)
  | _ => none



theorem afterDelivery (s : Sale Party Item) (term : Term) (cal : Calendar)
    (w : Window) (judgment delivered : Nat)
    (atJudgment : term.schedule cal judgment = .determined w)
    (atDelivery : term.schedule cal delivered = .determined w)
    (due : w.last ≤ judgment) (late : judgment < delivered)
    (facts : SeveralDebtors.ClaimFacts) (passes : facts.PassesTwoChecks)
    (ex : PerformanceInKind.ExceptionSource → Prop) (clear : ¬ ∃ reason, ex reason) :
    let hist := PerformanceHistory.fulfilled ⟨delivered, true⟩
    ∃ first last,
      deliveryCaseFromTerm s term cal judgment hist facts ex True = some first ∧
      deliveryCaseFromTerm s term cal delivered hist facts ex True = some last ∧
      first.MayDemandInKind s.buyer s.seller (.perform (.transferOwnership s.item)) ∧
      ¬last.MayDemandInKind s.buyer s.seller (.perform (.transferOwnership s.item)) ∧
      ¬Timely first.obligation := by
  have chain := s.deliveryBeforeAndAfter w.last judgment delivered due late facts passes ex clear True
  dsimp only
  refine ⟨_, _, ?_, ?_, chain.1, chain.2.2.1, chain.2.2.2⟩
  · simp [deliveryCaseFromTerm, atJudgment]
  · simp [deliveryCaseFromTerm, atDelivery]



def contractForPeriod (w : Window) (id : IdType) (item : Item) (price : Nat) (security : Security) :
    Contract IdType Item := ⟨id, item, price, w.last, security⟩

def firstPayable (w : Window) (arose : Nat) (p : EarlyPolicy) :=
  if p.permits then arose else w.first

def withPaymentPeriod {s : Sales IdType Party Item} (c : Case s) (w : Window)
    (_sameTerm : (s.contract c.side).dueDay = w.last) (arose : Nat) (_beforeWindow : arose ≤ w.first)
    (policy : EarlyPolicy) : Case s :=
  { c with earlyPaymentFrom := some (firstPayable w arose policy) }

theorem earliestDayFeedsSetoff {s : Sales IdType Party Item} (c : Case s) (w : Window)
    (same : (s.contract c.side).dueDay = w.last) (arose : Nat) (formed : arose ≤ w.first)
    (policy : EarlyPolicy) :
    (withPaymentPeriod c w same arose formed policy).payableFrom = firstPayable w arose policy := by
  have bound : firstPayable w arose policy ≤ w.last := by
    unfold firstPayable
    split
    · exact Nat.le_trans formed w.ordered
    · exact w.ordered
  simp [withPaymentPeriod, Case.payableFrom, same, Nat.min_eq_right bound]

private def prepayment : Term := .afterEvent ⟨some 10, none⟩ (.calendarDays 3 (by decide))




example :
    let s : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
    let hist := PerformanceHistory.fulfilled ⟨15, true⟩
    let facts : SeveralDebtors.ClaimFacts := ⟨True, False, False⟩
    ∃ first last,
      deliveryCaseFromTerm s prepayment {} 14 hist facts (fun _ => False) True = some first ∧
      deliveryCaseFromTerm s prepayment {} 15 hist facts (fun _ => False) True = some last ∧
      first.MayDemandInKind "покупатель" "продавец" (.perform (.transferOwnership 17)) ∧
      ¬last.MayDemandInKind "покупатель" "продавец" (.perform (.transferOwnership 17)) ∧
      ¬Timely first.obligation :=
  afterDelivery (⟨"продавец", "покупатель", 17, 120⟩ : Sale String Nat) prepayment {} ⟨11, 13, by decide⟩ 14 15 rfl rfl (by decide) (by decide)
    ⟨True, False, False⟩ ⟨trivial, fun h => h.1⟩ (fun _ => False) (fun ⟨_, h⟩ => h)





structure VendingPurchase (s : Sale Party Item) where
  paidAt : Nat
  cycleMinutes : Nat
  issuedAt : Option Nat
  notBeforePayment : ∀ minute, issuedAt = some minute → paidAt ≤ minute

def VendingPurchase.outstandingAfterCycle {s : Sale Party Item} (v : VendingPurchase s)
    (asOf : Nat) : Option (Obligation Party (SaleAct Item)) :=
  if v.paidAt + v.cycleMinutes < asOf && !(v.issuedAt.any fun minute => minute ≤ asOf)
  then some s.delivery else none

example :
    let s : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
    let purchase : VendingPurchase s := ⟨600, 3, none, by simp⟩
    purchase.outstandingAfterCycle 603 = none ∧
    purchase.outstandingAfterCycle 630 = some ⟨"продавец", "покупатель", .perform (.transferOwnership 17)⟩ :=
  ⟨rfl, rfl⟩

private def period : Window := (Window.mk 11 17 (by decide)).extendEnd ⟨[17, 18]⟩

private def accounts : Sales String String Nat :=
  ⟨"продавец", "покупатель", contractForPeriod period "А" 17 120 .unsecured,
    ⟨"Б", 18, 120, 11, .unsecured⟩, by decide⟩

private def settlement (policy : EarlyPolicy) : Case accounts :=
  let c : Case accounts := {
    opening := ⟨accounts.opening, {}, {}⟩
    side := .first
    performer := "исполнитель"
    notBuyer := by decide
    notSeller := by decide
    offer := ⟨.money false, .creditorKnewOrShouldKnow, .absent, false, true⟩
    monetary := ⟨false, rfl⟩
    internalBasis := .statutoryTransfer }
  withPaymentPeriod c period rfl 4 (by decide) policy





example :
    let ordinary := EarlyPolicy.betweenBusinesses none
    let permitted := EarlyPolicy.betweenBusinesses (some (.fromSource .terms))
    let z : Setoff (settlement ordinary) := ⟨8000, 8, .received 10, false⟩
    let zEarly : Setoff (settlement permitted) := ⟨8000, 8, .received 10, false⟩
    classify period ordinary 10 = .earlyWithoutRight ∧
    classify period (.ordinary none) 10 = .permittedEarly ∧
    classify period ordinary 11 = .withinPeriod ∧ classify period ordinary 19 = .withinPeriod ∧
    classify period ordinary 20 = .afterDeadline ∧ z.eventAsOf 10 = none ∧
    z.eventAsOf 11 = some ⟨11, 8000⟩ ∧ zEarly.eventAsOf 10 = some ⟨8, 8000⟩ ∧
    (zEarly.accounts 10).map (fun (r, _) => r.after.prices.balances) = .ok ⟨4000, 12000⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩




example :
    let s : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
    let timing := classify period (.betweenBusinesses none) 10
    let accepted : DatedDuty String (SaleAct Nat) := ⟨s.delivery, period.last, earlyHistory 10 true⟩
    let refused : DatedDuty String (SaleAct Nat) := ⟨s.delivery, period.last, earlyHistory 10 false⟩
    timing = .earlyWithoutRight ∧ ¬accepted.DueAndOutstanding 20 ∧
      DatedDutyLateAtClose refused 20 :=
  ⟨rfl, fun h => (by decide : ¬20 < 10) h.2, ⟨by decide, by decide, trivial⟩⟩

end Obligations.TimingOfSale
