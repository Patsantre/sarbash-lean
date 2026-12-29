import Dogma.ActiveDivisionShares
import Dogma.ActiveBalanceTests
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Plural.Active.Division.Tests
open Trials

def collect (face who paid : Nat) : Receipt :=
  {a:=banks face,p:=who,tape:=⟨[],[wire 9 who paid 10 4]⟩,t:=⟨10,4⟩,
    effect:=.fixed,priority:=.all,stakes:=holdings}

def receipt := collect 299 21 299
def agreed := {collect 300 21 300 with terms:=.written [(21,120),(22,130),(20,50)]}

theorem allThree :
    part receipt 21=some ⟨299,3⟩ ∧ claim receipt 21=none ∧
    claim receipt 20=some ⟨299,3⟩ ∧ claim receipt 22=some ⟨299,3⟩ ∧
    claim receipt 19=none ∧ ledger (collect 299 21 298)=none ∧
    settlement .agreedOnly .fixed 21 receipt.a receipt.tape receipt.t [] .absent=none ∧
    ledger receipt=some ⟨3,[(20,299),(21,299),(22,299)]⟩ ∧
    ledger (collect 299 20 299)=ledger receipt ∧ ledger (collect 299 22 299)=ledger receipt ∧
    ledger (collect 299 21 300)=ledger receipt ∧
    ledger {receipt with tape:=⟨[],[wire 9 21 199 10 3,wire 10 21 100 10 4]⟩}=ledger receipt ∧
    ledger {receipt with tape:=⟨[],[wire 9 21 199 10 3,wire 10 20 100 10 4]⟩}=none ∧
    ledger {receipt with tape:=⟨[],[wire 9 21 299 10 3,wire 10 20 299 10 4]⟩}=ledger receipt ∧
    ledger {receipt with tape:=⟨[],[wire 9 21 299 10 3,wire 9 20 299 10 4]⟩}=none ∧
    ledger {receipt with p:=20}=none ∧ ledger {receipt with terms:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem source :
    part (collect 300 21 300) 21=some ⟨300,3⟩ ∧
    part {collect 300 21 300 with method:=.stakes} 21=some ⟨150,1⟩ ∧
    ledger agreed=some ⟨1,[(20,50),(21,120),(22,130)]⟩ ∧
    ledger {agreed with method:=.stakes}=ledger agreed ∧
    part agreed 21=some ⟨120,1⟩ ∧ claim agreed 21=none ∧
    claim agreed 20=some ⟨50,1⟩ ∧ claim agreed 22=some ⟨130,1⟩ ∧
    ledger {agreed with terms:=.written [(20,50),(21,120),(22,131)]}=none ∧
    ledger {agreed with terms:=.written [(20,50),(21,120),(21,130)]}=none ∧
    ledger {agreed with terms:=.written [(20,170),(22,130)]}=none ∧
    ledger {agreed with terms:=.written [(20,170),(22,130),(21,0)]}
      =some ⟨1,[(20,170),(21,0),(22,130)]⟩ := by
  repeat' first | apply And.intro | rfl

def first := {collect 100 20 100 with tape:=Balance.Examples.competing,priority:=.first}
theorem address :
    ledger first=some ⟨3,[(20,100),(21,100),(22,100)]⟩ ∧
    ledger {first with priority:=.all}=none ∧
    ledger {first with priority:=.all,effect:=.acceptance}=ledger first ∧
    ledger {first with p:=21}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Division.Tests
