import Dogma.PromiseCreditPath
import Dogma.PromisePaidTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 21000000
namespace Dogma.Personal.Routes.Choice.Settled.Credit.Tests
open Choice.Tests (fact ask)
open Path.Cases (noRule)
open Settled.Tests (t d cash)
def cap (n : Nat) := {noRule with guaranty:={noRule.guaranty with totalPaymentLimit:=some n}}
def showCase (o : Decision) := (o.source,o.bound,o.document.what.units,
  o.effect.map fun x => (x.title.held,x.title.successor.units,x.title.successor.creditor,x.excess))
def check (e : Item Delivery) (c:=cap 1) (k:=fact) (j:=Evidence.no) :=
  (contractCase c k .uncovered j d t e).map (List.map showCase)
def supply (e : Item Delivery) :=
  (orderCase purchase 41 (ask 10) .uncovered .yes d t e).map (List.map showCase)
theorem amount :
    check (cash 2)=some [(.regular,some 1,2,some (99,1,3,1))] ∧
    check (cash 1)=some [(.regular,some 1,1,some (99,1,3,0))] ∧
    check (cash 101) noRule=some [(.regular,some 100,101,some (0,100,3,1))] ∧
    check (cash 22) noRule {fact with debt:={fact.debt with due:=20}}=
       some [(.regular,some 20,22,some (0,20,3,2))] ∧
    check (cash 21) noRule fact .unknown=some
      [(.regular,some 100,21,some (79,21,3,0)),(.statute,some 20,21,some (80,20,3,1))] ∧
    check (cash 22) Parts.deal=some [(.pact,some 20,22,some (80,20,3,2))] ∧
    supply (Settled.Tests.order 21)=some [(.statute,some 20,21,some (50,20,2,1))] ∧
    check (cash 1) {cap 1 with spent:=1}=some [(.regular,none,1,none)] := by
  repeat' first | apply And.intro | rfl

def no := some [(Source.regular,some 1,2,(none : Option (Nat × Nat × Nat × Nat)))]
theorem unknown :
    check {cash 2 with uid:=3}=no ∧ check {cash 2 with time:=fact.cut}=no ∧
    check {cash 2 with time:=⟨6,7⟩}=no ∧
    check {cash 2 with what:={(cash 2).what with recipient:=3}}=no ∧
    check {cash 2 with what:={(cash 2).what with giver:=2}}=no ∧
    check {cash 2 with what:={(cash 2).what with forKey:=7}}=no ∧
    check {cash 2 with deal:=18}=no ∧
    check (cash 21) Parts.deal {fact with means:=none}=some [(.pact,none,21,none)] ∧
    check (cash 21) Parts.deal {fact with prior:=none}=some [(.pact,some 0,21,none)] ∧
    supply {Settled.Tests.order 21 with uid:=71}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Settled.Credit.Tests
