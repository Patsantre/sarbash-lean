import Obligations.RecipientPayment
import Obligations.DatedDuty





namespace Obligations.ThirdPartyPayment
open PaymentAllocation DesignatedPayment PaymentComponents RecipientPayment

inductive Circumstance where
  | absent
  | existsButNotKnowable
  | creditorKnewOrShouldKnow
  deriving DecidableEq

inductive Performance where
  | money (debtorInDefault : Bool)
  | nonmonetary
  deriving DecidableEq

structure Offer313 where
  performance : Performance
  entrustment : Circumstance
  riskOfLosingRightOnLevy : Circumstance
  personalPerformanceRequired : Bool
  otherwiseProper : Bool
  deriving DecidableEq

def Offer313.overdueMoney (o : Offer313) : Bool :=
  o.performance == .money true





def Offer313.mustAccept (o : Offer313) : Bool :=
  o.otherwiseProper && !o.personalPerformanceRequired &&
    (o.overdueMoney || o.entrustment != .absent || o.riskOfLosingRightOnLevy != .absent)




def Offer313.creditorInDefault (o : Offer313) (refused : Bool) : Bool :=
  refused && o.mustAccept &&
    (o.overdueMoney || o.entrustment == .creditorKnewOrShouldKnow ||
      o.riskOfLosingRightOnLevy == .creditorKnewOrShouldKnow)

theorem personalPerformanceException (o : Offer313) (personal : o.personalPerformanceRequired = true)
    (refused : Bool) : o.mustAccept = false ∧ o.creditorInDefault refused = false := by
  simp [Offer313.mustAccept, Offer313.creditorInDefault, personal]

theorem overdueMoneyMustBeAccepted (o : Offer313) (money : o.performance = .money true)
    (proper : o.otherwiseProper = true) (substitutable : o.personalPerformanceRequired = false) :
    o.mustAccept = true ∧ o.creditorInDefault true = true := by
  simp [Offer313.mustAccept, Offer313.creditorInDefault, Offer313.overdueMoney, money, proper, substitutable]

example :
    let unknown : Offer313 := ⟨.nonmonetary, .existsButNotKnowable, .absent, false, true⟩
    let known := { unknown with entrustment := .creditorKnewOrShouldKnow }
    unknown.mustAccept = true ∧ unknown.creditorInDefault true = false ∧
      known.creditorInDefault true = true := ⟨rfl, rfl, rfl⟩




inductive InternalBasis where
  | statutoryTransfer
  | governedByAgreement
  | noStatutoryClaim



inductive SarbashBasis where
  | dischargesOwnDebt
  | agreedGift
  | independentUncompensatedInterest

def SarbashBasis.internal : SarbashBasis → InternalBasis
  | .dischargesOwnDebt | .agreedGift => .noStatutoryClaim
  | .independentUncompensatedInterest => .statutoryTransfer

inductive PayerPosition (Party Act : Type) where
  | statutoryClaim (claim : Option (DatedDuty Party Act))
  | consultAgreement

variable {Id Party Item : Type} {s : Sales Id Party Item} {t : Tender s}

structure ThirdPayment (t : Tender s) where
  file : PaymentFile t
  payer : Party
  distinctFromDebtor : payer ≠ s.buyer
  distinctFromCreditor : payer ≠ s.seller
  offer : Offer313
  isMoney : ∃ late, offer.performance = .money late
  internalBasis : InternalBasis



def InternalBasis.principalPosition (basis : InternalBasis) (s : Sales Id Party Item)
    (side : Side) (payer : Party) (before after : Nat) : PayerPosition Party (SaleAct Item) :=
  match basis with
  | .governedByAgreement => .consultAgreement
  | .noStatutoryClaim => .statutoryClaim none
  | .statutoryTransfer =>
    let claim := Money.paymentDuty s.buyer payer SaleAct.fromKopecks (before - after)
    .statutoryClaim (claim.map fun duty => ⟨duty, (s.contract side).dueDay, .pending⟩)






def ThirdPayment.positionAt [DecidableEq Id] [DecidableEq Party] (p : ThirdPayment t) (day : Nat) :
    Except Unresolved (Receipt s × PayerPosition Party (SaleAct Item)) := do
  let receipt ← p.file.asOf day
  return (receipt, p.internalBasis.principalPosition s t.contract p.payer
    (p.file.opening.debt t.contract).principal (receipt.after.debt t.contract).principal)

theorem offerAloneDoesNotTransferPrincipal [DecidableEq Id] [DecidableEq Party]
    (p : ThirdPayment t) (day : Nat) (noReceipt : p.file.handover.visibleCredit day = none)
    (basis : p.internalBasis = .statutoryTransfer) :
    (p.positionAt day).map (fun (r, right) => (r.after, right)) =
      .ok (p.file.opening, .statutoryClaim none) := by
  simp [ThirdPayment.positionAt, PaymentFile.asOf, noReceipt, basis, bind, Except.bind,
    pure, Except.pure, Except.map, InternalBasis.principalPosition, Money.paymentDuty]




theorem principalSplit (before : Debt) (paid : Nat) (priority : Priority) :
    let remaining := (before.settle paid priority).remaining.principal
    remaining + (before.principal - remaining) = before.principal := by
  have bound := remainingPrincipalBound before paid priority
  dsimp only
  omega

private def contracts : Sales Nat String Nat :=
  ⟨"продавец", "покупатель", ⟨1, 7, 120, 8, .unsecured⟩,
    ⟨2, 8, 120, 8, .unsecured⟩, by decide⟩

private def collection : Tender contracts :=
  ⟨.first, "получатель", { basis := .simplePaperFromAgent, identityProvedOn := some 8 }⟩

private def payment (authority : ProperRecipient.Authority) (basis : InternalBasis) :
    ThirdPayment collection where
  file := ⟨⟨contracts.opening, { costs := 2000 }, {}⟩,
    ⟨⟨9, 10000⟩, authority, none⟩⟩
  payer := "плательщик"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true, .creditorKnewOrShouldKnow, .absent, false, true⟩
  isMoney := ⟨true, rfl⟩
  internalBasis := basis




example :
    let result := (payment .authorized .statutoryTransfer).positionAt 9
    let lost := (payment .unauthorized .statutoryTransfer).positionAt 9
    let agreed := (payment .authorized .governedByAgreement).positionAt 9
    (payment .unauthorized .statutoryTransfer).offer.mustAccept = true ∧
    result.map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨4000, 12000⟩, .statutoryClaim (some ⟨⟨"покупатель", "плательщик", .perform (.pay 80)⟩, 8, .pending⟩)) ∧
    lost.map (fun (r, right) => (r.after.prices.balances, right)) =
      .ok (⟨12000, 12000⟩, .statutoryClaim none) ∧
    agreed.map Prod.snd = .ok .consultAgreement := ⟨rfl, rfl, rfl, rfl⟩

end Obligations.ThirdPartyPayment
