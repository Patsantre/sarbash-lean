import Dogma.WindupCommon
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace Dogma.Windup.Common.Tests
open Windup.Tests (fund order cut)
open Mortal.Tests (day)
def file (n : Nat) :=
  let f := Order.Tests.file (day 11)
  {f with property:={f.property with cash:=n}}
def plan : Fund.Plan :=
  {fund with opening:=⟨{fund.opening.obligation with units:=6,key:=71},(file 24).entry,[]⟩,
             law:={order with debt:=71},installment:=2}
def reserve (n := 6) (i := 41) (d := day 8) : Item Delivery := ⟨i,17,d,⟨80,2,8,.money 1,n⟩⟩
def onward : Item Delivery := ⟨42,17,day 16,⟨71,8,3,.money 1,6⟩⟩
def pay (n : Nat) (xs := [reserve 6,onward]) (other := 0) (p := plan) :=
  (assess (file n) p xs cut cut other).map fun z =>
    (z.ledger.reserved,z.ledger.used,z.reserveLeft,z.otherLeft)
theorem joint :
    Order.ready (file 18)=true ∧
    (Fund.funded plan cut cut [reserve 6,onward] 0).isSome=true ∧
    pay 18=none ∧ pay 23=none ∧ pay 24=some (6,6,0,0) ∧
    pay 24 [reserve 6]=some (6,0,6,0) ∧
    pay 24 [reserve 6,onward] 6=some (6,6,0,6) ∧
    pay 24 [reserve 6 1,onward]=none ∧ pay 24 [reserve 6 41 ⟨7,2⟩,onward]=none ∧
    pay 24 [reserve 6 41 ⟨11,1⟩,onward]=none ∧
    pay 24 [reserve 5,onward] 1=none ∧
    pay 24 [reserve 6,onward] 0 {plan with opening:={plan.opening with entry:={plan.opening.entry with known:=day 15}}}=none := by
  repeat' first | apply And.intro | rfl
def empty (n : Nat) := {file n with claims:=[]}
def ask (e : Order.Estate) := (assess e plan [reserve 6,onward] cut cut 0).isSome

theorem onlyReserve :
    ask (empty 10)=true ∧ ask (empty 9)=false ∧
    ask {empty 10 with complete:=.unknown}=false ∧
    ask {empty 10 with property:={(empty 10).property with shareholders:=[]}}=false ∧
    ask {empty 10 with unit:=2}=false ∧
    ask {empty 10 with property:={(empty 10).property with transfer:={ (empty 10).property.transfer with
      time:=(empty 10).entry.when}}}=false ∧
    ask {empty 10 with property:={(empty 10).property with transfer:={ (empty 10).property.transfer with
      what:={(empty 10).property.transfer.what with giver:=3}}}}=false ∧
    Order.ready (empty 4)=true ∧ Order.ready (empty 5)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Common.Tests
