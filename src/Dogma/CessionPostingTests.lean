import Dogma.CessionPosting
import Dogma.CessionMailTrials
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Dogma.Cession.Bank.Tests
open Cession.Trials Mail.Trials

def assignment (n : Nat) : Placement := ⟨bare,m,⟨3,6,true,true,n⟩,{},1,true,110,120⟩
def share := assignment 40
def remit : Instruction := ⟨51,m,2,120,40,⟨8,3⟩⟩
def booking : Posting := ⟨52,51,m,2,1,120,40,⟨9,2⟩,true⟩
def tariff : Charge := ⟨52,m,2,1,4,2,true,true⟩
def former := {booking with number:=110}
def toOld (k : Nat) (n := 40) :=
  (examine (assignment n) {remit with amount:=n} {former with amount:=n} endDay tariff
    .paragraph (inbox [letter m 3 9 k])).map fun z =>
      (z.intended,z.postedTo,z.prior,z.statement.map Mail.ReceiptLine.balance,z.expense.map Cost.Balance.openSum)

theorem notices :
    toOld 1=some (some 6,3,60,some 40,some 2) ∧
    toOld 2=some (some 6,3,60,none,some 2) ∧
    toOld 3=some (some 6,3,60,some 0,some 2) ∧
    toOld 1 100=some (some 6,3,0,some 100,some 2) ∧
    toOld 2 100=some (some 6,3,0,none,some 2) ∧
    toOld 3 100=some (some 6,3,0,some 0,some 2) ∧
    toOld 3 101=none ∧ toOld 1 0=none := by
  repeat' first | apply And.intro | rfl

def atNew (records : List Mail.Paper := []) (i := remit) (p := booking) (x := share) :=
  (examine x i p endDay tariff .paragraph (inbox [sentByNew] .writing records)).map fun z =>
    (z.intended,z.postedTo,z.waitForProof,z.statement.map Mail.ReceiptLine.credited)
def proven := {contract with arrived:=⟨9,1⟩}

theorem instruction :
    atNew []=some (some 6,6,true,some 40) ∧
    atNew [contract]=some (some 6,6,true,some 40) ∧
    atNew [proven]=some (some 6,6,false,some 40) ∧
    atNew [] {remit with number:=110}=some (some 3,6,true,some 40) ∧
    atNew [] {remit with number:=110} former=some (some 3,3,true,some 0) ∧
    atNew [] remit {booking with received:=false}=none ∧
    atNew [] remit {booking with order:=57}=none ∧
    atNew [] remit {booking with fromParty:=3}=none ∧
    atNew [] remit {booking with number:=119}=none ∧
    atNew [] remit {booking with booked:=⟨12,5⟩}=none ∧
    atNew [] remit {booking with reference:={m with id:=91}}=none ∧
    atNew [] remit booking {share with facts:={essential:=true}}=none ∧
    atNew [] remit booking {share with facts:={cashPartBan:=true}}=none ∧
    atNew [] remit booking {share with facts:={burden:=true}}=some (some 6,6,true,some 40) := by
  repeat' first | apply And.intro | rfl

def expense (a : Charge) (cit := true) (v := Cost.Reading.paragraph) (gs : List Approval := []) :=
  (examine {share with citizen:=cit,facts:={approvals:=gs}} remit booking endDay a v
    (inbox [x])).map fun z => (z.statement.map Mail.ReceiptLine.balance,z.expense.map Cost.Balance.openSum)

theorem charges :
    expense tariff=some (some 0,some 2) ∧
    expense {tariff with usual:=6}=some (some 0,some 0) ∧
    expense {tariff with caused:=false}=some (some 0,some 0) ∧
    expense {tariff with necessary:=false}=some (some 0,some 0) ∧
    expense tariff false=some (some 0,none) ∧
    expense tariff false .proposal=some (some 0,some 2) ∧
    expense tariff true .paragraph [⟨m,2,⟨5,1⟩,false⟩]=some (some 0,none) ∧
    expense {tariff with customer:=3}=some (some 0,none) ∧
    expense {tariff with posting:=51}=some (some 0,none) ∧
    expense {tariff with move:={m with next:=7}}=some (some 0,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Tests
