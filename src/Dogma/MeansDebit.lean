import Dogma.MeansSeries
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset



structure Order where
  account : Key
  owner : Person
  creditor : Person
  debt : Key
  deal : Deal
  currency : Nat
  atTime : Moment
  permit : Evidence
  deriving Repr, DecidableEq

structure Funds where
  account : Key
  owner : Person
  currency : Nat
  atTime : Moment
  amount : Nat
  deriving Repr, DecidableEq

structure Bank where
  order : Order
  funds : Funds
  deriving Repr, DecidableEq

def currentBank (b : Bank) (t : Moment) :=
  b.order.atTime == t && b.funds.atTime == t && b.order.account == b.funds.account &&
  b.order.currency == b.funds.currency && b.order.owner == b.funds.owner

def correct (a : Bond) (b : Bank) :=
  b.order.owner == a.debtor && b.order.creditor == a.creditor && b.order.debt == a.key && b.order.deal == a.deal &&
  a.conduct == .doAct && a.object == .money b.order.currency

def DueFrom (a : Bond) (b : Bank) (t : Moment) :=
  b.order.atTime=t ∧ b.funds.atTime=t ∧ b.order.account=b.funds.account ∧
  b.order.currency=b.funds.currency ∧ b.order.owner=b.funds.owner ∧
  b.order.owner=a.debtor ∧ b.order.creditor=a.creditor ∧ b.order.debt=a.key ∧ b.order.deal=a.deal ∧
  a.conduct=.doAct ∧ a.object=.money b.order.currency

theorem bank_iff (a : Bond) (b : Bank) (t : Moment) :
    (currentBank b t && correct a b) = true ↔ DueFrom a b t := by
  simp [currentBank,correct,DueFrom,and_assoc]

def debit (a : Bond) (b : Bank) (t : Moment) (owns permit : Bool) (left : Nat) :=
  if currentBank b t && correct a b && owns && permit then min left b.funds.amount else 0

theorem debit_iff (a : Bond) (b : Bank) (t : Moment) (owns permit : Bool) (left n : Nat)
    (pos : 0<n) :
    n ≤ debit a b t owns permit left ↔
    DueFrom a b t ∧ owns=true ∧ permit=true ∧ n ≤ left ∧ n ≤ b.funds.amount := by
  unfold debit
  rw [←bank_iff]
  cases (currentBank b t && correct a b) <;> cases owns <;> cases permit <;>
    simp [Nat.le_min] <;> omega


structure Instruction where
  account : Key
  deal : Deal
  debtor : Person
  creditor : Person
  debt : Key
  currency : Nat
  time : Moment
  presented : Nat

  accepted : Bool
  transferred : Nat
  deriving Repr, DecidableEq

def matchesBank (a : Bond) (b : Bank) (t : Moment) (i : Instruction) :=
  i.account == b.order.account && i.deal == a.deal && i.debtor == a.debtor &&
  i.creditor == a.creditor && i.debt == a.key && i.currency == b.order.currency &&
  i.time == t && i.accepted

def emptyAttempt (a : Bond) (b : Bank) (t : Moment) (left : Nat) (i : Instruction) :=
  currentBank b t && correct a b && b.order.permit == .yes && matchesBank a b t i &&
  decide (0<i.presented ∧ i.presented ≤ left) && i.transferred == 0 && b.funds.amount == 0

theorem empty_iff (a : Bond) (b : Bank) (t : Moment) (left : Nat) (i : Instruction) :
    emptyAttempt a b t left i=true ↔
    DueFrom a b t ∧ b.order.permit=.yes ∧ i.account=b.order.account ∧ i.deal=a.deal ∧
    i.debtor=a.debtor ∧ i.creditor=a.creditor ∧ i.debt=a.key ∧ i.currency=b.order.currency ∧
    i.time=t ∧ i.accepted=true ∧ 0<i.presented ∧ i.presented ≤ left ∧
    i.transferred=0 ∧ b.funds.amount=0 := by
  simp [emptyAttempt,matchesBank,correct,currentBank,DueFrom,and_assoc]

theorem noDebit (a : Bond) (b : Bank) (t : Moment) (left : Nat) (i : Instruction)
    (h : emptyAttempt a b t left i=true) (owns accessNow : Bool) :
    debit a b t owns accessNow left=0 ∧ i.transferred=0 := by
  simp only [emptyAttempt,Bool.and_eq_true,beq_iff_eq] at h
  simp [debit,h.2,h.1.2]

theorem stillCounts (a : Bond) (b : Bank) (t : Moment) (owns permit : Bool) (left n : Nat)
    (h : n ≤ debit a b t owns permit left) : n ≤ left := by
  unfold debit at h;split at h <;> omega
end Dogma.Secondary.Means.Instant
