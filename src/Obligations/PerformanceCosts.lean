import Obligations.DesignatedPayment





namespace Obligations.PerformanceCosts

inductive Role where
  | debtor
  | creditor
  deriving DecidableEq

inductive Expense where
  | performing
  | accepting
  | extraPerformanceCausedByCreditor
  | extraAcceptanceCausedByDebtor

inductive Source where
  | statute
  | otherLegalAct
  | contract
  | natureOfDuty
  | custom
  | otherUsualRequirement



inductive Basis where
  | generalRule
  | assigned (source : Source) (bearer : Role)

def bearer (expense : Expense) (basis : Basis := .generalRule) : Role :=
  match basis with
  | .assigned _ who => who
  | .generalRule =>
    match expense with
    | .performing | .extraAcceptanceCausedByDebtor => .debtor
    | .accepting | .extraPerformanceCausedByCreditor => .creditor

def bearsExpense {Party Act : Type} (duty : Obligation Party Act) (expense : Expense)
    (basis : Basis := .generalRule) : Party :=
  match bearer expense basis with
  | .debtor => duty.debtor
  | .creditor => duty.creditor




theorem deliveryCosts {Party Item : Type} (s : Sale Party Item) :
    bearsExpense s.delivery .performing = s.seller ∧
    bearsExpense s.delivery .accepting = s.buyer ∧
    bearsExpense s.delivery .extraPerformanceCausedByCreditor = s.buyer ∧
    bearsExpense s.delivery .extraAcceptanceCausedByDebtor = s.seller ∧
    bearsExpense s.delivery .performing (.assigned .contract .creditor) = s.buyer :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩




structure Transfer where
  receivedBySeller : Nat
  senderBankFee : Nat

def Transfer.debited (t : Transfer) := t.receivedBySeller + t.senderBankFee

open DesignatedPayment PaymentAllocation

def Transfer.post [DecidableEq IdType] {s : Sales IdType Party Item}
    (t : Transfer) (a : Accounts s) (contract : IdType) (day : Nat) :=
  a.payById contract day t.receivedBySeller



theorem separatelyPaidFee [DecidableEq IdType] {s : Sales IdType Party Item}
    (a : Accounts s) (side : Side) (day received fee : Nat) :
    let contract := (s.contract side).id
    let t : Transfer := ⟨received, fee⟩
    bearsExpense (s.sale side).payment .performing = s.buyer ∧
    t.debited = received + fee ∧ t.post a contract day = a.payById contract day received :=
  ⟨rfl, rfl, rfl⟩




example :
    let sales : Sales Nat String Nat := ⟨"продавец", "покупатель",
      ⟨1, 17, 120, 8, .unsecured⟩, ⟨2, 17, 120, 8, .unsecured⟩, by decide⟩
    let a : Accounts sales := ⟨sales.opening, { costs := 2000, useInterest := 3000 }, {}⟩
    let transfer : Transfer := ⟨10000, 200⟩
    transfer.debited = 10200 ∧ (transfer.post a 1 10).map (fun r => r.after.prices.balances)
      = .ok ⟨7000, 12000⟩ := ⟨rfl, rfl⟩

end Obligations.PerformanceCosts
