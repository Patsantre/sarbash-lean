import Dogma.PartialDestinationPosting
import Dogma.CashDesignationTests



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Cash.PartialDestination.Tests
open Destination
open Designation.Tests (protectedDebt second third money will propose)
open Promise.Window (names owed ask both)
open Obligations.Surety (RecoveryFile postAcrossLoans)
open Obligations.PaymentAllocation (Direction)

def limit (n : Nat) : Promise.Cover :=
  {names with guaranty := {names.guaranty with totalPaymentLimit := some n}}

def pairCase (cap : Nat) : Input :=
  ⟨limit cap,owed old,money,Designation.Tests.pair,protectedDebt,.no,.no⟩

def base := pairCase 69
def direct := Signal.only will
def toSecond := Signal.only {will with forKey := 8}
def withCash (i : Input) (n : Nat) := {i with cash := {i.cash with units := n}}
def plusTen (d : Nat) : Input :=
  {base with debts := {second with bond := loan 9 10,due := some d} :: base.debts}



def read (o : Outcome) :=
  (amounts o.book,o.rest.secured,o.rest.unsecured)

def observe (i : Input) (v : Reading) (s : Signal) := (post i v s).map read

theorem admissible : Facts base ∧ Facts (pairCase 70) ∧ Facts (plusTen 3) :=
  ⟨(check_iff ..).mp rfl,(check_iff ..).mp rfl,(check_iff ..).mp rfl⟩

theorem original :
    ask (limit 69) old money.whenPaid = some 69 ∧
    Designation.attaches (limit 69) (owed old) money.whenPaid = true ∧
    Designation.possible (limit 69) second.bond = false ∧
    initial base = ⟨69,1⟩ ∧
    (∀ s, propose s base.debts base.cash base.cover = none) ∧
    choose base .article direct = some (.target .appointed [protectedDebt]) ∧
    choose base .article .absent = some (.target .unsecured [second]) ∧
    choose base .article .contradictory = some (.stop .contradiction) ∧
    propose direct base.debts money (limit 70) = some (.target .appointed [protectedDebt]) ∧
    propose .absent base.debts money (limit 70) = some (.target .unsecured [second]) := by
  repeat' first | apply And.intro | rfl | exact fun _ => rfl

theorem onePayment :
    observe base .article direct = some ((40,0,0,0,none),30,0) ∧
    observe base .article toSecond = some ((0,40,0,0,none),69,1) ∧
    observe base .article .absent = some ((0,40,0,0,none),69,1) ∧
    observe base .article .unknown = some ((0,0,0,40,some .missingDirection),69,1) ∧
    observe base .article .contradictory = some ((0,0,0,40,some .contradiction),69,1) ∧
    observe base .article (.only {will with heard := .conflict}) =
      some ((0,0,0,40,some .contradiction),69,1) ∧
    observe base .article (.only {will with heard := .unknown}) =
      some ((0,0,0,40,some .missingDirection),69,1) ∧
    observe {base with debts := base.debts.reverse} .article .absent =
      observe base .article .absent ∧
    observe {base with debts := base.debts.reverse} .article direct =
      observe base .article direct := by
  repeat' first | apply And.intro | rfl

theorem fork :
    (compareReadings base .absent .article .fullPriority).1.map read =
      some ((0,40,0,0,none),69,1) ∧
    (compareReadings base .absent .article .fullPriority).2.map read =
      some ((40,0,0,0,none),30,0) ∧
    observe (pairCase 70) .fullPriority .absent = some ((0,40,0,0,none),70,0) ∧
    observe base .fullPriority direct = observe base .article direct ∧
    observe base .words (.only {will with sent := ⟨3,2⟩}) = some ((0,40,0,0,none),69,1) ∧
    observe base .article (.only {will with sent := ⟨3,2⟩}) = some ((40,0,0,0,none),30,0) ∧
    observe base .words (.only {will with sent := ⟨3,4⟩}) = some ((40,0,0,0,none),30,0) ∧
    observe base .article (.only {will with sent := ⟨3,4⟩, prompt := .unknown}) =
      some ((0,0,0,40,some .missingDirection),69,1) := by
  repeat' first | apply And.intro | rfl

theorem group :
    choose (plusTen 3) .article .absent = some (.stop .partialTie) ∧
    observe (plusTen 3) .article .absent = some ((0,0,0,40,some .partialTie),69,1) ∧
    observe (plusTen 3) .article direct = some ((40,0,0,0,none),30,0) ∧
    observe (plusTen 3) .context .absent = some ((0,32,8,0,none),69,1) ∧
    observe (plusTen 2) .context .absent = some ((0,30,10,0,none),69,1) ∧
    observe (plusTen 4) .context .absent = some ((0,40,0,0,none),69,1) ∧
    observe (withCash (plusTen 3) 39) .context .absent =
      some ((0,0,0,39,some .fraction),69,1) ∧
    observe (withCash (plusTen 3) 52) .context .absent = some ((2,40,10,0,none),68,0) ∧
    observe (plusTen 3) .context .contradictory = some ((0,0,0,40,some .contradiction),69,1) ∧
    observe {(plusTen 3) with debts := (plusTen 3).debts.reverse} .context .absent =
      observe (plusTen 3) .context .absent := by
  repeat' first | apply And.intro | rfl

theorem edges :
    observe (withCash base 1) .article direct = some ((1,0,0,0,none),69,0) ∧
    observe (withCash base 2) .article direct = some ((2,0,0,0,none),68,0) ∧
    observe (withCash base 39) .article direct = some ((39,0,0,0,none),31,0) ∧
    observe (withCash base 39) .article .absent = some ((0,39,0,0,none),69,1) ∧
    observe (withCash base 41) .article .absent = some ((0,40,0,1,some .carry),69,1) ∧
    observe (withCash base 41) .context .absent = some ((1,40,0,0,none),69,0) ∧
    observe (withCash base 70) .article direct = some ((70,0,0,0,none),0,0) ∧
    observe (withCash base 110) .article .absent = none ∧
    amounts (distribute extended (withCash base 110).cash base.debts .absent) =
      (70,40,0,0,none) ∧
    amounts (distribute extended (withCash (plusTen 3) 120).cash (plusTen 3).debts .absent) =
      (70,40,10,0,none) ∧
    Cash.left ⟨50,50⟩ 50 = ⟨50,0⟩ := by
  repeat' first | apply And.intro | rfl

def shared : Input := {base with cover :=
  {both with guaranty := {both.guaranty with totalPaymentLimit := some 69}}}

def beforeDefault : Input := {base with balance := owed {old with defaultAt := none}}

theorem attempts :
    covered shared = 69 ∧
    Designation.attaches shared.cover shared.balance shared.cash.whenPaid = true ∧
    Designation.possible shared.cover second.bond = true ∧
    post shared .article .absent = none ∧
    check {shared with cover := {shared.cover with words := .keys [7]}} = true ∧
    Promise.recover beforeDefault.cover beforeDefault.balance beforeDefault.cash.whenPaid = none ∧
    observe beforeDefault .article .absent = some ((0,40,0,0,none),69,1) ∧
    check {base with cover := {base.cover with signed := ⟨3,4⟩}} = false ∧
    check {base with debts := [protectedDebt,{second with secured := true}]} = false ∧
    check {base with debts := second :: base.debts} = false ∧
    check {base with debts := [protectedDebt,{second with bond := {second.bond with creditor := 5}}]} = false ∧
    check {base with debts := [protectedDebt,{second with bond := {second.bond with object := .money 2}}]} = false ∧
    check {base with balance := {base.balance with due := 69}} = false ∧
    check {base with otherSecurity := .unknown} = false ∧
    check {base with otherSecurity := .yes} = false ∧
    check {base with exception := .conflict} = false ∧
    check (withCash base 0) = false ∧ check (pairCase 0) = false ∧
    check {base with cover := {base.cover with spent := 69}} = false ∧
    covered {base with cover := {limit 70 with spent := 1}} = 69 ∧
    observe {base with cover := {limit 70 with spent := 1}} .article direct =
      observe base .article direct := by
  repeat' first | apply And.intro | rfl


theorem loss :
    ¬ ∃ f : Option Selection → Option Selection, ∀ s,
      f (propose s base.debts base.cash base.cover) = choose base .article s := by
  rintro ⟨f,g⟩
  have a : f none = some (.target .appointed [protectedDebt]) := g direct
  have b : f none = some (.target .unsecured [second]) := g .absent
  rw [a] at b
  cases b



def schedule (e : Entry) : Obligations.Security.Installments Key Person :=
  ⟨e.bond.key,e.bond.debtor,e.bond.creditor,e.born,e.bond.units,
    [⟨date e,e.bond.units⟩],by simp,[]⟩

def ledger (i : Input) : RecoveryFile Key Person :=
  {terms := i.cover.guaranty,loan := schedule i.anchor}



def direction (i : Input) : Signal → Option (Direction Key)
  | .absent => some .absent
  | .only m =>
    if implied explanation i.cash i.debts m == .yes then
      if m.sent == i.cash.whenPaid then some (.atPayment m.forKey)
      else if i.cash.whenPaid.earlier m.sent then some (.promptlyAfter m.forKey)
      else none
    else none
  | _ => none

def across (i : Input) (s : Signal) : Option (List (Key × Nat)) := do
  if !(check i && i.cover.spent == 0 &&
      i.debts.all (fun e => e.due.isSome)) then none else
  let [other] := front i.debts | none
  let d ← direction i s
  let rows ← (postAcrossLoans (ledger i) (schedule other) i.cash.whenPaid.day i.cash.units d).toOption
  return rows.map (fun a => (a.debt,a.amount))

def byKey (i : Input) (v : Reading) (s : Signal) : Option (List (Key × Nat)) := do
  let o ← post i v s
  return i.debts.map (fun e => (e.bond.key,credited o.book.rows e.bond.key))

theorem bridge :
    (ledger base).principalParts base.cash.whenPaid.day = .ok (initial base) ∧
    across base direct = some [(7,40),(8,0)] ∧
    across base .absent = some [(7,0),(8,40)] ∧
    across base direct = byKey base .article direct ∧
    across base .absent = byKey base .article .absent ∧
    across base toSecond = byKey base .article toSecond ∧
    across base (.only {will with sent := ⟨3,4⟩}) =
      byKey base .article (.only {will with sent := ⟨3,4⟩}) ∧
    direction base .contradictory = none ∧ across base .contradictory = none ∧
    direction base .unknown = none ∧ across base .unknown = none ∧
    across (plusTen 3) .absent = none ∧
    across (withCash base 41) .absent = some [(7,1),(8,40)] ∧
    across (withCash base 41) .absent = byKey (withCash base 41) .context .absent ∧
    across (withCash base 41) toSecond = none ∧
    observe (withCash base 41) .article toSecond = some ((0,40,0,1,some .carry),69,1) := by
  repeat' first | apply And.intro | rfl



theorem controls :
    let p := (withCash base 39).cash
    let es := third :: base.debts
    propose direct base.debts p = some (.target .appointed [protectedDebt]) ∧
    propose .absent base.debts p = some (.target .unsecured [second]) ∧
    propose .contradictory = some (.stop .contradiction) ∧
    propose (.only {will with heard := .unknown}) = some (.stop .missingDirection) ∧
    propose .absent base.debts (withCash base 110).cash = some (.stop .accounts) ∧
    front es = [third,second] ∧ propose .absent es = some (.stop .partialTie) ∧
    choose {base with debts := es} .article .absent = some (.stop .partialTie) ∧
    first (withCash base 41) .article .absent = some (.recorded .unsecured [⟨second,40⟩] 1) ∧
    Cash.post 8 90 = (60,30,0,0,none) ∧ Cash.post 5 90 = (45,45,0,0,none) ∧
    Cash.post 8 180 = (60,60,60,0,none) := by
  repeat' first | apply And.intro | rfl

theorem twoStages :
    let view := fun s => inAccount .fixedLast base.debts (policy .article base)
      base.cash s usual (principalAccount base)
    view direct = some ⟨0,0,30,0⟩ ∧ view .absent = some ⟨0,0,70,0⟩ ∧
    view .contradictory = none ∧
    ((initial base).apply 40).toUnsecured = 1 ∧
    ((initial base).apply 40).toSecured = 39 ∧
    ((initial base).apply 40 .securedFirstByAgreement).remaining = ⟨29,1⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Cash.PartialDestination.Tests
