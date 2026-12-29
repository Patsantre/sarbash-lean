import Dogma.PledgeCompanyTests
import Dogma.PledgeLedger
set_option autoImplicit false
set_option maxHeartbeats 8700000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Check
open Trial
def first (n : Nat) : Item Delivery := ⟨89,11,⟨1,3⟩,⟨7,0,1,.money 1,n⟩⟩
def after (n : Nat) (p := 4) : Item Delivery := ⟨91,11,⟨2,0⟩,⟨7,p,1,.money 1,n⟩⟩
def fixed : Input :=
  let i := currentOffer 4
  {i with offer:=none,facts:={i.facts with waived:=true}}
def event : Input :=
  {fixed with data:={fixed.data with words:=.event 27,catalogue:=[fixed.file.payment.primary.b]}}
def succession : List Route := [.death heirs,.company Company.Check.union]
def answerFor (i : Input) (xs : Payments) (r : Route) (s := Size.whole) :=
  (see i r .atRefusal s ⟨2,2⟩ xs).map fun w =>
    (w.obligor,w.account,w.why,w.claim.map (·.qty))
def both (i : Input) (xs : Payments) (s := Size.whole) :=
  succession.map fun r => answerFor i xs r s
def terms (p n : Nat) := both (currentOffer p n) ⟨[],[after 9]⟩
def one := some (4,Account.mk 10 1 1 0 0,(none : Option Effect),some 1)
def noMore := some (4,Account.mk 10 1 1 0 0,some Effect.declinedAll,(none : Option Nat))

theorem unchangedDocument :
    both fixed ⟨[],[]⟩ = [some (4,⟨10,10,10,0,0⟩,none,some 5),some (4,⟨10,10,10,0,0⟩,none,some 5)] ∧
    both fixed ⟨[],[after 9]⟩=[one,one] ∧
    both event ⟨[],[after 9]⟩=[one,one] ∧
    both event ⟨[first 9],[]⟩=[some (4,⟨1,1,1,0,0⟩,none,some 1),some (4,⟨1,1,1,0,0⟩,none,some 1)] ∧
    both event ⟨[first 4],[after 5]⟩=[some (4,⟨6,1,1,0,0⟩,none,some 1),some (4,⟨6,1,1,0,0⟩,none,some 1)] ∧
    answerFor fixed ⟨[],[after 9 0]⟩ .initial=some (0,⟨10,1,1,0,0⟩,none,some 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem differentLimits :
    answerFor event ⟨[],[]⟩ (.death small)=some (4,⟨10,10,3,0,0⟩,none,some 5) ∧
    answerFor event ⟨[],[after 9]⟩ (.death small)=some (4,⟨10,1,0,6,0⟩,none,some 1) ∧
    both event ⟨[],[after 10]⟩=[some (4,⟨10,0,0,0,0⟩,none,none),some (4,⟨10,0,0,0,0⟩,none,none)] ∧
    both event ⟨[],[after 11]⟩=[some (4,⟨10,0,0,1,1⟩,none,none),some (4,⟨10,0,0,1,1⟩,none,none)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem properBalance :
    terms 4 1=[noMore,noMore] ∧ terms 2 1=[noMore,noMore] ∧ terms 0 1=[one,one] ∧
    terms 4 10=[one,one] ∧
    both (currentOffer 2 5) ⟨[],[after 9]⟩ .alsoLiability=[one,one] ∧
    both (currentOffer 2 5) ⟨[],[after 1]⟩ .whole=
      [some (4,⟨10,9,9,0,0⟩,none,some 5),some (4,⟨10,9,9,0,0⟩,none,some 5)] ∧
    both (currentOffer 2 5) ⟨[],[after 1]⟩ .alsoLiability=
      [some (4,⟨10,9,9,0,0⟩,some .declinedOwn,none),some (4,⟨10,9,9,0,0⟩,some .declinedOwn,none)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem badHistory :
    both fixed ⟨[],[after 9 0]⟩=[none,none] ∧
    both fixed ⟨[],[after 9 2]⟩=[none,none] ∧
    both (currentOffer 4 1) ⟨[],[{after 9 with uid:=90}]⟩=[none,none] ∧
    both fixed ⟨[],[{after 9 with uid:=fixed.file.payment.paid.delivery.uid}]⟩=[none,none] ∧
    both (currentOffer 4 1) ⟨[],[{after 9 with time:=⟨2,1⟩}]⟩=[none,none] ∧
    both fixed ⟨[first 1],[{after 1 with uid:=89}]⟩=[none,none] ∧
    both fixed ⟨[],[after 3,{after 6 with uid:=92,time:=⟨1,9⟩}]⟩=[none,none] ∧
    both event ⟨[first 10],[]⟩=[none,none] ∧
    both {event with data:={event.data with catalogue:=[]}} ⟨[],[after 9]⟩=[none,none] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Check
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
