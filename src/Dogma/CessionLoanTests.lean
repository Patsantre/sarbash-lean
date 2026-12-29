import Dogma.CessionLoanLoss
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 18000
namespace Dogma.Cession.Exchange.Bank.Tests
open Cession.Trials (m)
open Exchange.Trials (f defect payIn)

def item := f (.sale 1 80 ⟨7,1⟩) 100
def loan : Bilateral.History.DealFile :=
  ⟨some ⟨81,100,⟨21,0⟩,⟨9,6,1,60⟩⟩,101,⟨82,100,⟨21,1⟩,⟨101,9,6,.money 1,60⟩⟩⟩
def fee : Item Delivery := ⟨83,100,⟨22,1⟩,⟨102,6,9,.money 1,5⟩⟩
def credit : Credit := ⟨m,23,1,loan,102,6,fee,⟨23,2⟩⟩
def facts (a j : Nat) : Need := ⟨credit,88,⟨23,2⟩,.yes,a,j⟩
def ask (n : Need) (c := credit) (t := Moment.mk 22 1) (s := Moment.mk 23 2)
    (price := 80) (v := Return.Test.list) :=
  recover item defect c n t s [payIn price] v

theorem principal :
    ask (facts 0 0)=some (.invalid (.due 80 5)) ∧
    ask (facts 2 1)=some (.invalid (.due 80 2)) ∧
    ask (facts 5 0)=some (.invalid (.due 80 0)) ∧
    ask (facts 0 0) credit ⟨22,1⟩ ⟨23,2⟩ 29=some (.invalid (.due 29 5)) ∧
    ask (facts 0 0) credit ⟨22,1⟩ ⟨23,2⟩ 80 .together=some (.invalid .outside) ∧
    ask (facts 2 4)=some (.invalid .assess) ∧
    ask (facts 6 0)=none ∧
    ask (facts 0 0) credit ⟨22,0⟩=none ∧
    ask (facts 0 0) credit ⟨22,1⟩ ⟨23,1⟩=none ∧
    ask {facts 0 0 with forced:=.unknown}=none ∧
    ask {facts 0 0 with defect:=87}=none := by
  repeat' first | apply And.intro | rfl

def test (c : Credit) := ask {facts 0 0 with account:=c} c
def paidAs (d : Delivery) := test {credit with receipt:={fee with what:=d}}
theorem controls :
    test {credit with loan:={loan with terms:=none}}=none ∧
    test {credit with loan:={loan with issue:={loan.issue with time:=⟨20,1⟩}}}=none ∧
    test {credit with loan:={loan with issue:={loan.issue with what:=⟨101,9,3,.money 1,60⟩}}}=none ∧
    test {credit with contract:=25}=none ∧
    test {credit with transfer:={m with next:=7}}=none ∧
    test {credit with receipt:={fee with deal:=17}}=none ∧
    test {credit with receipt:={fee with uid:=71}}=none ∧
    test {credit with receipt:={fee with uid:=82}}=none ∧
    test {credit with known:=⟨22,0⟩}=none ∧
    paidAs ⟨101,6,9,.money 1,5⟩=none ∧ paidAs ⟨102,2,9,.money 1,5⟩=none ∧
    paidAs ⟨102,6,10,.money 1,5⟩=none ∧ paidAs ⟨102,6,9,.money 2,5⟩=none ∧
    paidAs ⟨102,6,9,.money 1,7⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Exchange.Bank.Tests
