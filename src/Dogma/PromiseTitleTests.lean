import Dogma.PromiseTitle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace Dogma.Personal.Transfer.Single.Tests
open Promise.Window
def atStart : Moment := ⟨3,2⟩
def atEnd : Moment := ⟨3,3⟩
def rates : Replacement.Attributes := ⟨⟨3,1⟩,some 10,some 9⟩
def cash (n : Nat) : Item Delivery := ⟨5,11,atEnd,⟨100,2,1,.money 1,n⟩⟩
def debt := owed old
def amount (e : Item Delivery) (c:=names) (d:=rates) (t:=atEnd) (x:=debt) :=
  (process c x d atStart t e).map fun y =>
    (y.2.held,y.2.successor.units,y.2.successor.creditor,y.2.terms,y.1.debt.free,y.1.excessP)

theorem sameReceipt :
    amount (cash 40)=some (30,40,2,rates,30,0) ∧
    amount (cash 70)=some (0,70,2,rates,0,0) ∧
    amount (cash 80)=some (0,70,2,rates,0,10) ∧
    amount (cash 40) names rates atEnd {debt with due:=37}=some (0,37,2,rates,0,3) ∧
    amount (cash 50) {names with guaranty:={names.guaranty with totalPaymentLimit:=some 40}}=
      some (30,40,2,rates,0,10) ∧
    amount (cash 40) names rates atEnd {debt with due:=71}=none ∧
    amount (cash 0)=none := by
  repeat' first | apply And.intro | rfl

theorem notAnother :
    amount {cash 40 with what:={(cash 40).what with forKey:=7}}=none ∧
    amount {cash 40 with what:={(cash 40).what with giver:=0}}=none ∧
    amount {cash 40 with what:={(cash 40).what with recipient:=0}}=none ∧
    amount {cash 40 with what:={(cash 40).what with object:=.money 2}}=none ∧
    amount {cash 40 with time:=atStart}=none ∧
    amount (cash 40) names rates atStart=none ∧
    amount (cash 40) names {rates with due:=atEnd}=none ∧
    amount {cash 40 with deal:=12}=none ∧
    amount (cash 40) {names with guaranty:={names.guaranty with id:=7}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Single.Tests
