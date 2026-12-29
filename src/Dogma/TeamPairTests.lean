import Dogma.TeamPair
import Dogma.TeamReimburseTests
import Dogma.TeamAllocationTests
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 12000
namespace Dogma.Personal.Team.Book.Account.Pair.Trial
open Cases Account.Tests
open Refund.Test (transfer)
def v : Form := ⟨Act.clause,[⟨2,63⟩,⟨3,7⟩],false,.silent⟩
def other := {v with limited:=true}
def weight (i : Person) := if i=2 then 2 else 3
def receiptsOf := [line 1 2 2 63,line 2 3 3 7]
def f : Refund.Case := ⟨v,signed v,⟨4,0⟩,⟨4,2⟩,⟨5,5⟩,2,receiptsOf,[transfer 1 3 6],weight⟩
def resolve (c : Refund.Case) := calculate c 3 none Allocation.single

theorem two :
    resolve f=some ⟨29,0⟩ ∧ resolve {f with cut:=⟨5,0⟩}=some ⟨35,0⟩ ∧
    resolve {f with returns:=[transfer 1 3 6,transfer 2 3 29]}=some ⟨0,0⟩ ∧
    resolve {f with returns:=[transfer 1 3 6,transfer 2 3 30]}=none ∧
    resolve {f with weight:=fun i => if i=2 then 0 else 1}=none ∧
    resolve {f with weight:=fun i => if i=3 then 0 else 1}=none ∧
    resolve {f with weight:=fun i => if i=2 then 1 else 2}=none ∧
    resolve {f with bank:=[line 1 2 2 63,line 2 2 3 7]}=some ⟨36,0⟩ ∧
    resolve {f with bank:=[line 1 3 2 63,line 2 2 3 7],returns:=[transfer 1 2 6 3]}=some ⟨0,15⟩ := by
  repeat' first | apply And.intro | rfl

theorem document :
    Act.divide v.header ([sign v 1,sign other 2,sign v 3].map project) f.due .yes
      2 3 0 63 7 2 3 6 0=some ⟨29,0⟩ ∧
    resolve {f with signatures:=[sign v 1,sign other 2,sign v 3]}=none ∧
    resolve {f with form:=other,signatures:=signed other}=none ∧
    resolve {f with signatures:=[sign v 1,sign v 2]}=none ∧
    resolve {f with payer:=3}=none ∧
    resolve {f with settled:=⟨4,3⟩}=none ∧
    resolve {f with settled:=⟨4,1⟩}=none ∧ resolve {f with cut:=⟨4,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def replaceSecond (e : Line) := resolve {f with bank:=[line 1 2 2 63,e]}
def replaceReturn (e : Line) := resolve {f with returns:=[e]}
theorem actualPayments :
    replaceSecond (line 2 0 3 7)=none ∧ replaceSecond (line 2 3 3 6)=none ∧
    replaceSecond (line 2 3 3 7 false)=none ∧
    replaceSecond (line 2 3 3 7 true 5)=none ∧
    replaceSecond {line 2 3 3 7 with uid:=101}=none ∧
    replaceReturn {transfer 1 3 6 with uid:=102}=none ∧
    replaceReturn {transfer 1 3 6 with time:=⟨4,2⟩}=none ∧
    replaceReturn (transfer 1 2 6 3)=none ∧ replaceReturn (transfer 1 3 6 1)=none ∧
    replaceReturn {transfer 1 3 6 with what:={(transfer 1 3 6).what with received:=false}}=some ⟨35,0⟩ ∧
    resolve {f with returns:=[transfer 1 3 6,transfer 1 3 6]}=none := by
  repeat' first | apply And.intro | rfl

theorem sameReceipt :
    calculate {f with bank:=[{line 2 2 2 70 with uid:=101}]} 3 none
      (Allocation.Tests.splitOne v.parts)=some ⟨36,0⟩ ∧
    Refund.portion {f with bank:=[{line 2 2 2 70 with uid:=101}]} (.allocated none
      (Allocation.Tests.splitOne v.parts)) 3=some (0,180,5) ∧
    Refund.portion f (.allocated none Allocation.single) 3=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.Pair.Trial
