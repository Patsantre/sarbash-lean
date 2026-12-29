import Dogma.AssumptionHearing
import Dogma.MeansInstantTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Secondary.Means.Instant



def concise (b : Bank) (t : Moment) (owns permit : Bool) : Option Account :=
  if currentBank b t then
    some ⟨b.order.owner,b.order.creditor,b.order.debt,b.order.deal,b.order.currency,
      b.order.atTime,owns && permit,b.funds.amount⟩
  else none

theorem concise_iff (b t owns permit) :
    (concise b t owns permit).isSome=true ↔
      b.order.atTime=t ∧ b.funds.atTime=t ∧ b.order.account=b.funds.account ∧
        b.order.currency=b.funds.currency ∧ b.order.owner=b.funds.owner := by
  have h : (concise b t owns permit).isSome=true ↔ currentBank b t=true := by
    cases k : currentBank b t <;> simp [concise,k]
  simp [h,currentBank,and_assoc]

theorem sameBank (a : Relation) (b t owns permit left) (ok : currentBank b t=true) :
    (concise b t owns permit).map (fun z => min left (availableAt a z t))=
      some (debit a.debt b t owns permit left) := by
  have h := ok
  simp only [currentBank,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  simp [availableAt,concise,h.1,withdraw,debit,correct,ok,and_assoc]
  by_cases g : a.debt.debtor=b.order.owner ∧ a.debt.creditor=b.order.creditor ∧
      a.debt.key=b.order.debt ∧ a.debt.deal=b.order.deal ∧
      a.debt.conduct=.doAct ∧ a.debt.object=.money b.order.currency ∧ owns=true ∧ permit=true
  · obtain ⟨u,v,k,j,p,r,o,e⟩ := g
    simp [u,v,k,j,p,r,o,e]
  · simp [eq_comm (a:=b.order.owner),eq_comm (a:=b.order.creditor),
      eq_comm (a:=b.order.debt),eq_comm (a:=b.order.deal),g]

namespace Test
open Dogma.Secondary.Trials Dogma.Secondary.Means.Trials Dogma.Assumption.Later
def small (d : Facts) (a : Account) :=
  let b := {d.principal.b with debtor:=3}
  let h := (item 100 d).history
  seek ⟨true,true,false⟩ .subsidiaryFirst .uncovered b 2 ⟨1,0⟩ due cut h
    (quote (changed b 2 ⟨1,0⟩) {} (other (passive 0)) a cut 0 3 100)
def forged :=
  let b := {wrongMoney.principal.b with debtor:=3}
  seek ⟨true,true,false⟩ .subsidiaryFirst .uncovered b 2 ⟨1,0⟩ due cut (item 100 wrongMoney).history
    (some ⟨3,cut,100,⟨0,100,0⟩⟩)
def otherOrder (d : Deal) :=
  {item 100 noOther with bank:={bank 100 with order:={(bank 100).order with deal:=d}}}
theorem twoDates :
    concise {bank 100 with funds:=(bank 100 ⟨6,4⟩).funds} cut true true=none ∧
    concise {bank 100 with order:=(bank 100 ⟨6,6⟩).order} cut true true=none ∧
    concise (bank 100) cut true true=some (account 100) := by decide

theorem comparable :
    let open_ := some (Assessment.mk 100 100 0 100)
    small noOther (account 100)=some ⟨100,100,100,0⟩ ∧
    small wrongMoney (account 100)=open_ ∧
    small noOther {account 100 with currency:=2}=open_ ∧
    small noOther {account 100 with deal:=18}=open_ ∧
    small noOther {account 100 with asOf:=⟨6,4⟩}=none ∧
    small noOther {account 100 with asOf:=⟨6,6⟩}=none ∧
    small noOther (account 0)=open_ ∧
    small noOther {account 100 with owner:=3}=open_ ∧
    small noOther {account 100 with holder:=4}=open_ ∧
    small noOther {account 100 with debtKey:=8}=open_ ∧
    small noOther (account 30)=some ⟨100,100,30,70⟩ ∧
    forged=none ∧
    covered (item 100 wrongMoney)=[[100,0,0,100,100,0,0,0]] ∧
    covered (otherOrder 18)=[[100,0,0,100,100,0,0,0]] ∧
    covered (otherOrder 17)=[[100,0,100,0,0,0,0,0]] := by
  dsimp only; repeat' first | apply And.intro | rfl
end Test
end Dogma.Secondary.Means.Instant
