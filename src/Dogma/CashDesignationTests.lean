import Dogma.CashDesignation
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000
namespace Dogma.Personal.Cash.Designation.Tests
open Destination Promise.Window
def protectedDebt : Entry := ⟨old.debt,0,some 2,true⟩
def second : Entry := ⟨loan 8 40,1,some 3,false⟩
def third := {second with bond:=loan 9 50}
def pair := [protectedDebt,second]
def money : Payment := ⟨22,⟨3,3⟩,0,1,.money 1,40⟩
def will : Message := {payment:=22,byWhom:=0,toWhom:=1,forKey:=7,mode:=.document,sent:=⟨3,3⟩}
def propose (s : Signal) (es:=pair) (p:=money) (c:=names) :=
  pick c (owed old) p es protectedDebt s

theorem priorities :
    propose (.only will)=some (.target .appointed [protectedDebt]) ∧
    propose .absent=some (.target .unsecured [second]) ∧
    propose .absent pair.reverse=some (.target .unsecured [second]) ∧
    propose .unknown=some (.stop .missingDirection) ∧
    propose .absent (third::pair)=some (.stop .partialTie) ∧
    propose (.only will) (third::pair)=some (.target .appointed [protectedDebt]) ∧
    propose .absent [protectedDebt,{second with secured:=true}]=none ∧
    propose .absent pair {money with payer:=4}=some (.stop .accounts) ∧
    propose .absent pair {money with units:=110}=some (.stop .accounts) ∧
    propose .absent pair money {names with guaranty:={names.guaranty with totalPaymentLimit:=some 69}}=none ∧
    start rule money pair .absent usual=.recorded .unsecured [⟨second,40⟩] 0 ∧
    start rule money pair (.only will) usual=.recorded .appointed [⟨protectedDebt,40⟩] 0 := by
  repeat' first | apply And.intro | rfl

def small (k : Key) : File := ⟨loan k 1,⟨0,1⟩,some ⟨3,2⟩⟩
def named (k : Key) : Entry := ⟨(small k).debt,0,some 2,k==7⟩
def common := {both with guaranty:={both.guaranty with totalPaymentLimit:=some 2},catalogue:=[(small 7).debt,(small 8).debt]}
def single := {common with words:=.keys [7]}
def test (c : Promise.Cover) (d : Option Moment) :=
  pick c (owed {small 7 with defaultAt:=d}) {money with units:=1}
    [named 7,named 8] (named 7) .absent

theorem clash :
    ask common (small 7)=some 1 ∧ ask common (small 8)=some 1 ∧
    (1,1)∈Promise.allocate common (owed (small 7)) (owed (small 8)) money.whenPaid ∧
    test common (some ⟨3,2⟩)=none ∧ test common none=none ∧
    ask single {small 7 with defaultAt:=none}=none ∧
    test single none=some (.target .unsecured [named 8]) ∧
    test single (some ⟨3,2⟩)=test single none ∧
    test {single with signed:=⟨3,4⟩} none=none ∧
    propose .absent pair money both=none := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Personal.Cash.Designation.Tests
