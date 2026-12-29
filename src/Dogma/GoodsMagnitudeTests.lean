import Dogma.GoodsMagnitudePrice
import Dogma.RecourseGoodsTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace Dogma.Plural.RecourseGoods.Magnitude.Cases
open RecourseGoods.Tests (file grain receipt build closed endAt goods
  reference priceUnit refund sign signed deed)
open ShareBack.Contract (Deed)
def item := file grain 1 [11]
def give := receipt 31 4 10 20 1
def model := build item [give] none true
def origin := {model with fungible := .unknown,quote:=none}
def termsOf : Deed := {deed with duty:=item,terms:=.personal [(11,.give 90)]}
def valued (n : Nat) (r := origin) :=
  {r with quote:=some ⟨item,closed,reference,n,.yes⟩}
def reimbursed (n : Nat) := later (valued 10) endAt [refund 51 5 11 n priceUnit]

theorem unit :
    Payout.ledger origin.r = some ⟨1,1,0,0⟩ ∧
    portion origin 11 = none ∧ portion model 11 = none ∧
    share origin 11 = some ⟨1,2⟩ ∧ share origin 10 = none ∧ share origin 12 = none ∧
    valuation origin reference 11 = none ∧
    demand model .inKind 11 = none ∧
    share goods 11 = some ⟨12,3⟩ ∧ share goods 12 = some ⟨12,3⟩ := by
  repeat' first | apply And.intro | rfl

theorem assumed :
    share (valued 10) 11 = some ⟨1,2⟩ ∧ share (valued 9) 11 = some ⟨1,2⟩ ∧
    wholeUnits (valued 10) reference 11 = some ⟨10,11,.doAct,priceUnit,5⟩ ∧
    outstanding (valued 9) reference 11 = some (priceUnit,⟨9,2⟩) ∧
    wholeUnits (valued 9) reference 11 = none ∧
    wholeUnits (reimbursed 3) reference 11 = some ⟨10,11,.doAct,priceUnit,2⟩ ∧
    share (reimbursed 5) 11 = some ⟨1,2⟩ ∧
    outstanding (reimbursed 5) reference 11 = none ∧
    valuation (reimbursed 6) reference 11 = some ⟨priceUnit,⟨10,2⟩,⟨10,0,2⟩⟩ := by
  repeat' first | apply And.intro | rfl

theorem checks :
    share (build item [] none true) 11 = none ∧
    share (build item [give,give] none true) 11 = none ∧
    share (signed (sign termsOf [10,11]) origin) 11 = none ∧
    share (signed (sign termsOf [10]) origin) 11 = some ⟨1,2⟩ ∧
    assess (valued 0) reference = none ∧
    assess (valued 10) {reference with place:=99} = none ∧
    assess {origin with quote:=some ⟨item,endAt,reference,10,.yes⟩} reference = none ∧
    assess {origin with quote:=some ⟨item,closed,reference,10,.unknown⟩} reference = none ∧
    assess (later (valued 10) endAt [refund 51 5 11 5 priceUnit 9]) reference = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.RecourseGoods.Magnitude.Cases
