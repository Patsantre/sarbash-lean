import Dogma.CessionFreight
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Votes.Freight.Tests
open Cession.Trials (m)
open Cession.Ban.Trials (advance goods late moneyRow)
open Cession.Votes.Trials (offer)

def estimate : Estimate := ⟨m,75,100,1,10,30,.yes⟩
def condition : Clause := ⟨false,true,false⟩
def consent : Approval := ⟨m,2,⟨5,1⟩,false⟩
def quote (e : Evidence) (sig : List Approval) (last : Item Delivery)
    (k := condition) (d := estimate) :=
  review goods m (offer 100) {d with significant:=e} k sig (advance 10 5 ++ [last])

theorem conditions :
    quote .yes [] (late 5 0) = some (0,.no) ∧
    quote .no [] (late 5 0) = some (0,.yes) ∧
    quote .unknown [] (late 5 0) = some (0,.unknown) ∧
    quote .unknown [consent] (late 5 0) = some (0,.yes) ∧
    quote .conflict [consent] (late 5 0) = some (0,.conflict) ∧
    quote .yes [consent] (late 5 1) = some (5,.no) ∧
    quote .yes [consent] (late 5 0) = some (0,.yes) ∧
    quote .yes [{consent with waivesCost:=true}] (late 5 1) = some (0,.yes) ∧
    quote .no [] (late 5 0) {condition with prohibition:=true} = some (0,.no) ∧
    quote .yes [consent] (late 5 0) {condition with lawBars:=true} = some (0,.no) ∧
    quote .yes [] (late 5 1) condition {estimate with toNew:=5} = some (0,.no) ∧
    quote .no [] (late 5 1) condition {estimate with toNew:=5} = some (0,.yes) := by
  repeat' first | apply And.intro | rfl

theorem controls :
    quote .yes [{consent with transfer:={m with next:=4}}] (late 5 0)=some (0,.no) ∧
    quote .yes [{consent with date:=⟨5,2⟩}] (late 5 0)=some (0,.no) ∧
    quote .yes [consent] (moneyRow 5 0 11 5 6)=none ∧
    quote .yes [consent] (moneyRow 5 0 2 5 6)=none ∧
    quote .yes [consent] (moneyRow 3 1 3 5 6)=none ∧
    quote .yes [consent] (moneyRow 5 0 3 5 4)=some (5,.no) ∧
    quote .yes [consent] (late 5 0) condition {estimate with object:=9}=none ∧
    quote .yes [consent] (late 5 0) condition {estimate with quantity:=90}=none ∧
    quote .yes [consent] (late 5 0) condition {estimate with about:={m with old:=8}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Votes.Freight.Tests
