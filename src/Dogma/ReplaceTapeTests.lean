import Dogma.ReplaceTape
import Dogma.ReplaceJoinedTests
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Dogma.Injury.Replace.Other.Together.Tape.Tests
open Together.Tests (original money later delivery)
open Units.Tests (first)
open Replace.Trials (r far newPrice)
def read (xs : Deliveries) (f := original) :=
  (run delivery f xs r [newPrice 12 9] (some {far with freight:=3,other:=1})).map
    fun w => (w.2.1,w.2.2.difference.openAmount,w.2.2.more.openAmount)
def missing := {money with what:={money.what with recipient:=7}}
def early := {money with time:=⟨11,0⟩}
theorem sequence :
    read [first,money,later]=[(7,0,1)] ∧
    read [first,later]=[(7,7,1)] ∧
    read [first,missing,later]=[(7,7,1)] ∧
    read [first,early,later]=[] ∧
    read [first,{money with uid:=first.uid},later]=[] ∧
    read [first,money,money,later]=[] ∧
    read [first,later,money]=[] ∧
    read [first,later] {original with paid:=[money]}=[] ∧
    shipments original [first,money,later]=[first] ∧
    payments original [first,money,later]=[money,later] := by
  repeat' first | apply And.intro | rfl
theorem contrast :
    Together.Tests.check [first,money] [later]=[(7,7,1,0)] ∧
    Together.Tests.check [first] [money,later]=[(7,0,1,0)] ∧
    read ([first,money]++[later])=read ([first]++[money,later]) := by
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Injury.Replace.Other.Together.Tape.Tests
