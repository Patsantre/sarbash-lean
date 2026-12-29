import Obligations.ThirdPartyPayment
import Obligations.UnilateralExercise






namespace Obligations.SubstitutePerformance
open PaymentAllocation DesignatedPayment ThirdPartyPayment RecipientPayment

variable {Id Party Item : Type} {s : Sales Id Party Item}

structure Case (s : Sales Id Party Item) where
  opening : Accounts s
  side : Side
  performer : Party
  notBuyer : performer ≠ s.buyer
  notSeller : performer ≠ s.seller
  offer : Offer313
  monetary : ∃ late, offer.performance = .money late
  internalBasis : InternalBasis

  earlyPaymentFrom : Option Nat := none

def Case.payableFrom (c : Case s) : Nat :=
  let due := (s.contract c.side).dueDay
  c.earlyPaymentFrom.elim due (min due)

def Case.total (c : Case s) := (c.opening.debt c.side).total



def Case.applyEvent [DecidableEq Id] (c : Case s) (event : Option AmountOnDay) :
    Except Unresolved (Receipt s × PayerPosition Party (SaleAct Item)) := do
  let receipt ← match event with
    | none => pure ⟨c.opening, 0⟩
    | some e => c.opening.payById (s.contract c.side).id e.day e.amount
  return (receipt, c.internalBasis.principalPosition s c.side c.performer
    (c.opening.debt c.side).principal (receipt.after.debt c.side).principal)





structure Setoff (c : Case s) where
  activeAmount : Nat
  activeReadyFrom : Nat
  declaration : UnilateralExercise.Delivery
  barred : Bool := false

variable {c : Case s}

def Setoff.readyDay (z : Setoff c) := max z.activeReadyFrom c.payableFrom




def Setoff.eventAsOf (z : Setoff c) (asOf : Nat) : Option AmountOnDay := do
  let delivered ← z.declaration.day
  if c.offer.mustAccept && !z.barred && decide (delivered ≤ asOf) && decide (z.readyDay ≤ asOf)
  then some ⟨z.readyDay, min z.activeAmount c.total⟩ else none

def Setoff.remainingActive (z : Setoff c) (asOf : Nat) :=
  z.activeAmount - (z.eventAsOf asOf).elim 0 AmountOnDay.amount

def Setoff.activeClaim (z : Setoff c) (asOf : Nat) : Option (Obligation Party (SaleAct Item)) :=
  Money.paymentDuty s.seller c.performer SaleAct.fromKopecks (z.remainingActive asOf)

def Setoff.accounts [DecidableEq Id] (z : Setoff c) (asOf : Nat) :=
  c.applyEvent (z.eventAsOf asOf)

theorem deliveredAndReady (z : Setoff c) (delivered asOf : Nat)
    (entitled : c.offer.mustAccept = true) (permitted : z.barred = false)
    (arrived : z.declaration.day = some delivered) (seen : delivered ≤ asOf)
    (mature : z.readyDay ≤ asOf) :
    z.eventAsOf asOf = some ⟨z.readyDay, min z.activeAmount c.total⟩ := by
  simp [Setoff.eventAsOf, arrived, entitled, permitted, seen, mature]

theorem noDeclarationNoSetoff (z : Setoff c) (day : Nat) (absent : z.declaration = .undelivered) :
    z.eventAsOf day = none ∧ z.remainingActive day = z.activeAmount := by
  simp [Setoff.eventAsOf, Setoff.remainingActive, absent, UnilateralExercise.Delivery.day]

theorem bothClaimsReducedEqually (z : Setoff c) (asOf : Nat) (e : AmountOnDay)
    (done : z.eventAsOf asOf = some e) :
    z.remainingActive asOf + e.amount = z.activeAmount ∧ c.total - e.amount + e.amount = c.total := by
  have capped : e.amount = min z.activeAmount c.total := by
    cases h : z.declaration.day with
    | none => simp [Setoff.eventAsOf, h] at done
    | some day =>
      simp [Setoff.eventAsOf, h] at done
      rcases done with ⟨_, rfl⟩
      rfl
  simp [Setoff.remainingActive, done, capped]
  omega



theorem setoffUpdatesAccounts [DecidableEq Id] (z : Setoff c) (asOf : Nat) (e : AmountOnDay)
    (done : z.eventAsOf asOf = some e) :
    (z.accounts asOf).map (fun (r, _) =>
      ((r.after.debt c.side).total, z.remainingActive asOf, r.after.debt (other c.side))) =
      .ok (c.total - e.amount, z.activeAmount - e.amount, c.opening.debt (other c.side)) := by
  have idOK : s.lookup (s.contract c.side).id = some c.side := by
    cases c.side
    · exact (lookupContractIds s).1
    · exact (lookupContractIds s).2
  have result := designatedResult c.opening (s.contract c.side).id e.day e.amount c.side idOK
  have eqSum := PaymentComponents.settlementConserves (c.opening.debt c.side) e.amount
    (c.opening.charges c.side).priority
  have excess := (PaymentComponents.lastInLine (c.opening.debt c.side) e.amount
    (c.opening.charges c.side).priority).2
  have balance : ((c.opening.debt c.side).settle e.amount
      (c.opening.charges c.side).priority).remaining.total = c.total - e.amount := by
    unfold Case.total
    omega
  cases entry : c.opening.payById (s.contract c.side).id e.day e.amount with
  | error err => simp [entry, Except.map] at result
  | ok r =>
    simp [entry, Except.map] at result
    simp [Setoff.accounts, Case.applyEvent, Setoff.remainingActive, done, entry, bind,
      Except.bind, pure, Except.pure, Except.map, result.1, result.2.1, balance]

inductive DepositGround where
  | none
  | creditorAbsentAtPlace
  | incapableWithoutRepresentative
  | uncertainCreditor
  | creditorInDelay
  deriving DecidableEq




inductive DepositOutcome (lodgedOn : Nat) where
  | held
  | collected (day : Nat) (afterLodging : lodgedOn ≤ day)
  | lawfullyReturned (day : Nat) (afterLodging : lodgedOn ≤ day)

def DepositOutcome.creditVisible {lodgedOn : Nat} (outcome : DepositOutcome lodgedOn)
    (asOf : Nat) : Bool :=
  decide (lodgedOn ≤ asOf) && match outcome with
    | .lawfullyReturned day _ => decide (asOf < day)
    | _ => true

structure Deposit (c : Case s) where
  lodged : AmountOnDay
  withinDebt : lodged.amount ≤ c.total
  ground : DepositGround
  outcome : DepositOutcome lodged.day

def Deposit.eventAsOf (d : Deposit c) (asOf : Nat) : Option AmountOnDay :=
  if c.offer.mustAccept && d.ground != .none && decide (c.payableFrom ≤ d.lodged.day) &&
      d.outcome.creditVisible asOf
  then some d.lodged else none

def Deposit.accounts [DecidableEq Id] (d : Deposit c) (asOf : Nat) :=
  c.applyEvent (d.eventAsOf asOf)

theorem actualReturnUndoesCredit (d : Deposit c) (returned asOf : Nat)
    {afterLodging : d.lodged.day ≤ returned} (h : d.outcome = .lawfullyReturned returned afterLodging) (byNow : returned ≤ asOf) :
    d.eventAsOf asOf = none := by
  simp [Deposit.eventAsOf, DepositOutcome.creditVisible, h, Nat.not_lt.mpr byNow]






structure PrincipalShares where
  original : Nat
  performer : Nat
  deriving DecidableEq

structure Recovery where
  toOriginal : Nat
  toPerformer : Nat
  unused : Nat
  deriving DecidableEq

def PrincipalShares.recover (q : PrincipalShares) (available : Nat) : Recovery :=
  let original := min q.original available
  let performer := min q.performer (available - original)
  ⟨original, performer, available - original - performer⟩

theorem recoveryProtectsOriginal (q : PrincipalShares) (available : Nat) :
    let paid := q.recover available
    paid.toOriginal + paid.toPerformer + paid.unused = available ∧
    (0 < paid.toPerformer → paid.toOriginal = q.original) ∧
    paid.toPerformer ≤ q.performer := by
  simp only [PrincipalShares.recover]
  omega




def Case.principalShares [DecidableEq Id] (c : Case s) (event : Option AmountOnDay) :
    Except Unresolved (Option PrincipalShares) := do
  let (receipt, _) ← c.applyEvent event
  match c.internalBasis with
  | .governedByAgreement => return none
  | .noStatutoryClaim => return some ⟨(receipt.after.debt c.side).principal, 0⟩
  | .statutoryTransfer =>
    let before := (c.opening.debt c.side).principal
    let after := (receipt.after.debt c.side).principal
    return some ⟨after, before - after⟩

private def sales : Sales String String Nat where
  seller := "продавец"
  buyer := "покупатель"
  first := ⟨"А", 17, 120, 8, .securedOtherwise⟩
  second := ⟨"Б", 19, 120, 8, .unsecured⟩
  distinct := by decide

private def deal : Case sales where
  opening := ⟨sales.opening, {}, {}⟩
  side := .first
  performer := "плательщик"
  notBuyer := by decide
  notSeller := by decide
  offer := ⟨.money false, .creditorKnewOrShouldKnow, .absent, false, true⟩
  monetary := ⟨false, rfl⟩
  internalBasis := .statutoryTransfer




example :
    let z : Setoff deal := ⟨8000, 10, .received 14, false⟩
    z.eventAsOf 13 = none ∧ z.eventAsOf 14 = some ⟨10, 8000⟩ ∧
    z.activeClaim 13 = some ⟨"продавец", "плательщик", .perform (.pay 80)⟩ ∧
    z.activeClaim 14 = none ∧
    (z.accounts 14).map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨4000, 12000⟩, .statutoryClaim
        (some ⟨⟨"покупатель", "плательщик", .perform (.pay 80)⟩, 8, .pending⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩




example :
    let early : Setoff deal := ⟨15000, 10, .deemedDelivered 6, false⟩
    let barred : Setoff deal := { early with barred := true }
    let prepay : Case sales := { deal with earlyPaymentFrom := some 5 }
    let allowedEarly : Setoff prepay := ⟨8000, 4, .received 6, false⟩
    early.eventAsOf 8 = none ∧ early.eventAsOf 10 = some ⟨10, 12000⟩ ∧
    early.remainingActive 10 = 3000 ∧ barred.eventAsOf 20 = none ∧
    allowedEarly.eventAsOf 6 = some ⟨5, 8000⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩




example :
    let deposit : Deposit deal := ⟨⟨10, 8000⟩, by decide, .creditorAbsentAtPlace,
      .collected 14 (by decide)⟩
    let returned : Deposit deal := { deposit with outcome := .lawfullyReturned 14 (by decide) }
    let noGround : Deposit deal := { deposit with ground := .none }
    deposit.eventAsOf 9 = none ∧ deposit.eventAsOf 10 = some ⟨10, 8000⟩ ∧
    deposit.eventAsOf 14 = some ⟨10, 8000⟩ ∧ returned.eventAsOf 13 = some ⟨10, 8000⟩ ∧
    (returned.accounts 14).map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨12000, 12000⟩, .statutoryClaim none) ∧ noGround.eventAsOf 14 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩




example :
    let z : Setoff deal := ⟨8000, 10, .received 14, false⟩
    let shares := deal.principalShares (z.eventAsOf 14)
    shares.map (Option.map fun q => q.recover 5000) = .ok (some ⟨4000, 1000, 0⟩) ∧
    shares.map (Option.map fun q => q.recover 3000) = .ok (some ⟨3000, 0, 0⟩) :=
  ⟨rfl, rfl⟩

end Obligations.SubstitutePerformance
