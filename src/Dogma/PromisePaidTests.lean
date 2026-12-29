import Dogma.PromisePaidSame
import Dogma.PromiseRoutedTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
namespace Dogma.Personal.Routes.Choice.Settled.Tests
open Choice.Tests (fact ask)
open Path.Cases (noRule)
def t : Moment := ⟨6,6⟩
def d : Replacement.Attributes := ⟨⟨1,0⟩,some 10,some 9⟩
def cash (n : Nat) : Item Delivery := ⟨10,17,t,⟨100,3,1,.money 1,n⟩⟩
def order (n : Nat) : Item Delivery := ⟨10,11,t,⟨41,2,1,.money 1,n⟩⟩
def showCase (a : Record) :=
  (a.kind,a.limit,a.title.map fun z => (z.held,z.successor.units,z.successor.creditor))
def apply (e : Item Delivery) (v:=Evidence.no) (c:=Parts.deal) (p:=fact) :=
  (contractCase c p .uncovered v d t e).map (List.map showCase)
def due (e : Item Delivery) (v:=Evidence.yes) (k:=ask 10) :=
  (orderCase purchase 41 k .uncovered v d t e).map (List.map showCase)

theorem split :
    apply (cash 20)=some [(.pact,some 20,some (80,20,3))] ∧
    apply (cash 20) .yes=some [(.statute,some 20,some (80,20,3))] ∧
    apply (cash 20) .no noRule=some [(.regular,some 100,some (80,20,3))] ∧
    apply (cash 21) .unknown noRule=some
      [(.regular,some 100,some (79,21,3)),(.statute,some 20,none)] ∧
    apply (cash 21)=some [(.pact,some 20,none)] ∧
    apply (cash 1) .no Parts.deal {fact with prior:=none}=some [(.pact,some 0,none)] ∧
    apply (cash 1) .no Parts.deal {fact with means:=none}=some [(.pact,none,none)] ∧
    apply (cash 20) .conflict=some [] := by
  repeat' first | apply And.intro | rfl

theorem origin :
    due {order 20 with uid:=71}=none ∧
    due {order 20 with uid:=71} .unknown=none ∧
    due {order 20 with time:=purchase.purchase.concluded}=none ∧
    due {order 20 with time:=⟨6,7⟩}=none ∧
    due (order 20)=some [(.statute,some 20,some (50,20,2))] := by
  repeat' first | apply And.intro | rfl

theorem parties :
    due (order 20)=some [(.statute,some 20,some (50,20,2))] ∧
    due (order 21) .unknown=some
      [(.regular,some 70,some (49,21,2)),(.statute,some 20,none)] ∧
    due {order 20 with uid:=5}=some [(.statute,some 20,none)] ∧
    apply {cash 20 with uid:=3}=some [(.pact,some 20,none)] ∧
    apply {cash 20 with time:=fact.cut}=some [(.pact,some 20,none)] ∧
    apply {cash 20 with what:={(cash 20).what with giver:=2}}=some [(.pact,some 20,none)] ∧
    apply {cash 20 with what:={(cash 20).what with forKey:=7}}=some [(.pact,some 20,none)] ∧
    apply {cash 20 with what:={(cash 20).what with recipient:=2}}=some [(.pact,some 20,none)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Settled.Tests
