import Dogma.RemedyUponRefund
import Dogma.RemedyClassTests

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Main.Scope.OnReceipt.Tests
open Guarantee
open Scope.Trial (grant)
def sample (n m : Nat) : Matter Nat :=
  let d := Initiative.Limit.copy bank
  ⟨91,d,[Issuance.sealed (Initiative.Limit.page d)],100,1,builder,.unjustifiedCall,
    Guarantee.order,⟨8,5,⟨9,1⟩,bill⟩,Ledger.money 21 12 1 8 n,
    ⟨22,5,⟨13,3⟩,⟨21,2,3,.money 1,m,true⟩⟩,⟨13,6⟩⟩
def part := sample 40 40
def petition : Item Motion := ⟨26,7,⟨13,5⟩,⟨7,11,2,1,22,.restitution⟩⟩
def first := {part with cut:=⟨13,3⟩}
def single := {part with debt:={part.debt with basis:=.unilateral}}
def named (n : Nat) : Reference Nat := ⟨91,.unjustifiedCall,7,11,1,2,22,n⟩
theorem outstanding :
    refer part petition = none ∧ refer first petition = none ∧
    route part = some (named 40) ∧ route first = some (named 40) ∧
    route {first with cut:=⟨13,2⟩} = none ∧
    filed first petition=false ∧ filed part petition=true ∧ route single=some (named 40) ∧
    route (sample 40 39) = some (named 39) ∧ route (sample 39 40) = none ∧
    route (sample 101 40) = none ∧ refer (sample 100 40) petition = some (named 40) := by
  repeat' first | apply And.intro | rfl

def changeBack (s : Refund) := route {part with back:={part.back with what:=s}}
def two : Provision Nat := ⟨91,.unjustifiedCall,.restitution,17⟩
theorem sameRelation :
    changeBack {part.back.what with received:=false}=none ∧
    changeBack {part.back.what with payment:=20}=none ∧
    changeBack {part.back.what with fromParty:=1}=none ∧
    changeBack {part.back.what with toParty:=1}=none ∧
    route {part with debt:={builder with creditor:=4}} = none ∧
    route {part with breach:=.lateDelivery}=none ∧
    route {part with claim:={part.claim with what:={bill with amount:=39}}}=none ∧
    remedies first none=none ∧ remedies first (some [grant 92])=some [] ∧
    remedies first (some [grant 92,two,grant 91])=some [two,grant 91] ∧
    consult (sample 100 40) petition (some [grant 92,two,grant 91])=some [two] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Main.Scope.OnReceipt.Tests
