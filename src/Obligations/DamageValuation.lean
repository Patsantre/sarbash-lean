import Obligations.StatutoryTransfer
import Obligations.PlaceOfPerformance



namespace Obligations.Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key : Type}

inductive Issue (Key : Type) where
  | chronology | scope | incomplete | conflictingEntry (id : Key)
  | factNeeded (id : Key) | priceDate | marketEvidence (item : Key)
  | estimateRequired (id : Key) | invalidEstimate (id : Key) | penaltyEvidence | interestEvidence | intentEvidence | liabilityEvidence
  | minimumPenaltyUnitUnresolved | electionEvidence | conflictingElections | incompatibleCredit | replacementExists
  deriving DecidableEq

inductive PriceBasis where | statute | otherLegalAct | agreement deriving DecidableEq

structure Quote (Key : Type) where
  item : Key
  place : Key
  currency : Key
  day : Nat
  unitPrice : Nat
  known : Moment
  deriving DecidableEq




structure Market (Key : Type) where
  place : Key
  currency : Key
  voluntary : Option Moment := none
  filed : Option Moment := none

  judgmentPrices : Option Moment := none
  special : Option (PriceBasis × Key × Nat) := none
  quotes : List (Quote Key) := []

def Market.basis (m : Market Key) (asOf : Moment) : Except (Issue Key) (Key × Nat) := do
  if let some (_,place,day) := m.special then
    if asOf.day < day then throw .priceDate
    return (place,day)
  let visible := fun (t : Option Moment) => t.filter (fun stamp => !asOf.before stamp)
  if let some decided := visible m.judgmentPrices then
    let some filed := visible m.filed | throw .chronology
    if decided.before filed then throw .chronology
    return (m.place,decided.day)
  if let some satisfied := visible m.voluntary then return (m.place,satisfied.day)
  if let some filed := visible m.filed then return (m.place,filed.day)
  throw .priceDate

def Market.value [DecidableEq Key] (m : Market Key) (item : Key) (qty : Nat) (asOf : Moment) :
    Except (Issue Key) Nat := do
  if qty == 0 then return 0
  let (place,day) ← m.basis asOf
  let prices := (m.quotes.filter (fun q => q.item == item && q.place == place && q.currency == m.currency &&
    q.day == day && !asOf.before q.known)).map Quote.unitPrice
  let [p] := prices.eraseDups | throw (.marketEvidence item)
  return qty*p




structure Trading where
  expectedRevenue : Nat
  expectedCosts : Nat
  actualRevenue : Nat
  actualCosts : Nat
  deriving DecidableEq

def Trading.shortfall (t : Trading) : Nat :=
  (t.expectedRevenue+t.actualCosts) - (t.expectedCosts+t.actualRevenue)

inductive Amount (Key : Type) where
  | established (value : Nat) (known : Moment)

  | reviewedExpense (current : Nat) (known throughTime : Moment) (covered : Nat)
  | localPrice (item : Key) (quantity : Nat)


  | judicial (ruling : Option (Moment × Nat))
  deriving DecidableEq

def Amount.value [DecidableEq Key] (a : Amount Key) (m : Market Key) (id : Key) (asOf : Moment) :
    Except (Issue Key) Nat := do
  match a with
  | .established n known | .reviewedExpense n known _ _ => if asOf.before known then throw (.factNeeded id) else return n
  | .localPrice item qty => m.value item qty asOf
  | .judicial ruling =>
    let some (stamp,n) := ruling | throw (.estimateRequired id)
    if asOf.before stamp then throw (.estimateRequired id)
    if n == 0 then throw (.invalidEstimate id)
    return n

inductive Harm (Key : Type) where

  | actual (amount : Amount Key)


  | profit (opportunity : Evidence) (trading : Trading)
  | estimatedProfit (amount : Amount Key)

structure Head (Key : Type) where


  id : Key
  arises : Moment
  attributable : Evidence
  harm : Harm Key

structure Valuation where
  actual : Nat := 0
  profit : Nat := 0
  deriving DecidableEq

def Head.value [DecidableEq Key] (h : Head Key) (m : Market Key) (cut asOf : Moment) :
    Except (Issue Key) Valuation := do
  if cut.before h.arises then return {}
  let some caused := h.attributable.atTime asOf | throw (.factNeeded h.id)
  if !caused then return {}
  match h.harm with
  | .actual a => return {actual := ← a.value m h.id asOf}
  | .estimatedProfit a => return {profit := ← a.value m h.id asOf}
  | .profit opportunity trading =>
    let some possible := opportunity.atTime asOf | throw (.factNeeded h.id)
    return {profit := if possible then trading.shortfall else 0}

theorem costsSavedReduceLoss (revenue saved : Nat) :
    (Trading.mk revenue saved 0 0).shortfall = revenue-saved := by simp [Trading.shortfall]

theorem provedLossNeedsValuation [DecidableEq Key] (id : Key) (m : Market Key) (cut asOf : Moment) :
    (Head.mk id cut (.decided true asOf) (.actual (.judicial none))).value m cut asOf =
      .error (.estimateRequired id) := by
  simp [Head.value,Evidence.atTime,Moment.before,Amount.value,bind,Except.bind]
  rfl

end Obligations.Damages
