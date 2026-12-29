import Dogma.OutageJudgment
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
namespace Dogma.Injury.Estimate.Outage.Share.Tests
open Redress.Fault.Trials (day)
open Outage.Trials (clients)
def loss : Basis := ⟨3,day 4,day 7,clients .unknown 4,.yes,.yes⟩
def op (n : Nat) : Hearing := ⟨day 8,loss,Outage.Trials.order n⟩
def seen (r n) := decideCase r loss (day 9) (some (op n)) 7
def entry (x : Hearing) := decideCase .divisible loss (day 9) (some x) 7
def equalSplit : List Client := [⟨21,1,.yes⟩,⟨22,1,.yes⟩,⟨23,4,.no⟩,⟨24,1,.no⟩]

theorem unequal :
    low loss.clients=2 ∧ high loss.clients=6 ∧ margin loss.clients=7 ∧
    seen .clients 2=.approximate 2 ∧ seen .clients 6=.approximate 6 ∧
    seen .clients 4=.assess ∧ seen .divisible 4=.approximate 4 ∧
    seen .divisible 1=.assess ∧ seen .divisible 7=.assess ∧
    seen .divisible 0=.assess ∧ seen .divisible 1000000=.assess ∧
    low equalSplit=2 ∧ high equalSplit=2 ∧ margin equalSplit=7 ∧
    compatible .divisible (clients .conflict 4) 3=false ∧
    compatible .divisible (⟨21,2,.no⟩::loss.clients) 2=false := by decide
theorem subsequent :
    entry {op 4 with atTime:=⟨6,9⟩}=.assess ∧ entry {op 4 with atTime:=day 7}=.approximate 4 ∧
    entry {op 4 with atTime:=⟨9,1⟩}=.assess ∧
    entry {op 4 with evidence:={loss with clients:=clients .unknown 5}}=.assess ∧
    entry {op 4 with order:={(op 4).order with episode:=5}}=.rejectedOrder ∧
    entry {op 4 with order:={(op 4).order with fair:=false}}=.rejectedOrder ∧
    entry {op 4 with order:={(op 4).order with known:=⟨9,1⟩}}=.assess ∧
    decideCase .divisible loss (day 9) none 7=.assess ∧
    decideCase .divisible loss (day 6) (some (op 4)) 7=.unsettled ∧
    decideCase .divisible {loss with cause:=.no} (day 9) (some (op 4)) 7=.causeMissing ∧
    decideCase .divisible {loss with cause:=.unknown} (day 9) (some (op 4)) 7=.unsettled ∧
    decideCase .divisible loss (day 9) (some (op 4)) 900=.approximate 4 := by decide
def x : Client := ⟨1,1,.yes⟩
def y : Client := ⟨2,2,.unknown⟩
def simple := {loss with clients:=[x,y]}
def test (xs : List Client) (r := Rule.clients) :=
  decideCase r simple (day 9) (some {op 1 with evidence:={simple with clients:=xs}}) 3

theorem composition :
    test [x,y]=.approximate 1 ∧ test [y,x]=.approximate 1 ∧
    test [x,y] .divisible=.approximate 1 ∧ test [y,x] .divisible=.approximate 1 ∧
    test [x,y,x]=.assess ∧ test [y,y]=.assess ∧ test [x]=.assess ∧
    test [x,{y with margin:=3}]=.assess ∧ test [x,{y with who:=3}]=.assess ∧
    test [{y with breakdown:=.no},x] .divisible=.assess := by decide
end Dogma.Injury.Estimate.Outage.Share.Tests
