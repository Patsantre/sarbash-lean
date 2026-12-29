import Dogma.PluralReceipt
import Dogma.PluralMailTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5400
namespace Dogma.Plural.External.Tests
open Active Trials Inside

def request (x : History) (receiver := 21) (d := 10) (atTime := When.entire) : Inside.Demand :=
  {x:=x,d:=d,receiver:=receiver,whenPaid:=atTime,agreement:=.absent}

def goods := sides 7 true true 1 (.thing 8)
def firstThree := wire 7 21 3 10 2 10 (.thing 8)
def nextFour := wire 8 21 4 10 3 11 (.thing 8)
def surplus := wire 9 20 5 10 4 11 (.thing 8)
def partialReceipt := hist goods [firstThree]
def allGoods := hist goods [firstThree,nextFour]
def excessGoods := hist goods [firstThree,nextFour,surplus]
def receivedGoods := request allGoods

theorem goodsAreDivided :
    remaining partialReceipt 11 20=some 4 ∧
    part (request partialReceipt) 20=none ∧
    part (request partialReceipt 21 10 .soFar) 20=some ⟨3,2⟩ ∧
    remaining allGoods 11 20=some 0 ∧
    part receivedGoods 20=some ⟨7,2⟩ ∧ part receivedGoods 21=some ⟨7,2⟩ ∧
    reimburse receivedGoods 21=none ∧ reimburse receivedGoods 20=some ⟨7,2⟩ ∧
    reimburse receivedGoods 22=none ∧ sheet (request allGoods 20)=none ∧
    part (request allGoods 21 11) 20=some ⟨7,2⟩ ∧
    sheet (request allGoods 21 11 .soFar)=sheet receivedGoods ∧
    sheet (request excessGoods)=sheet receivedGoods ∧ sheet (request excessGoods 20)=none ∧
    sheet {receivedGoods with agreement:=.unknown}=none ∧
    reimburse {receivedGoods with agreement:=.written [(21,3),(20,4)]} 20=some ⟨4,1⟩ ∧
    reimburse {receivedGoods with agreement:=.written [(21,4),(20,4)]} 20=none ∧
    reimburse {receivedGoods with agreement:=.written [(21,4),(21,3)]} 20=none ∧
    sheet (request (hist equipment [delivery]) 20)=none := by decide

def singleReceipt := hist goods [wire 6 21 7 10 3 11 (.thing 8)]
def inHalf := hist (sides 5 false true 2) [wire 5 21 5 10 2 11]

theorem divided :
    remaining singleReceipt 10 20=some 0 ∧
    sheet (request singleReceipt)=sheet receivedGoods ∧
    reimburse (request c 20) 21=some ⟨40,2⟩ ∧ reimburse (request c 21) 20=some ⟨60,2⟩ ∧
    reimburse (request d 20) 21=some ⟨40,2⟩ ∧ reimburse (request d 21) 20=some ⟨60,2⟩ ∧
    remaining inHalf 10 21=some 5 ∧ remaining inHalf 11 20=some 0 ∧
    reimburse (request inHalf 21 11) 20=some ⟨5,4⟩ ∧
    reimburse (request inHalf 21 10) 20=none ∧
    reimburse (request second) 20=none ∧
    reimburse (request {second with effect:=.acceptance}) 20=some ⟨100,2⟩ ∧
    reimburse (request (showMail [afterSecond] 11)) 20=some ⟨100,2⟩ := by decide

end Dogma.Plural.External.Tests
