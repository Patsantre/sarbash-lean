import Dogma.TeamReimburseOnce
import Dogma.TeamReimburseTests
import Dogma.TeamAllocationTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
namespace Dogma.Personal.Team.Book.Account.Refund.Check
open Cases Account.Tests Allocation.Tests
def paidTwo : Case := ⟨two,signed two,⟨4,0⟩,⟨4,1⟩,⟨5,2⟩,2,[one],[],fun _ => 1⟩
def actualTwo := Posting.allocated none (splitOne two.parts)

theorem twice :
    good paidTwo=false ∧
    portion paidTwo actualTwo 2=some (2,0,2) ∧ portion paidTwo actualTwo 3=some (0,2,2) ∧
    portion {paidTwo with returns:=[Test.transfer 1 3 1]} actualTwo 3=some (0,0,2) ∧
    portion {paidTwo with returns:=[Test.transfer 1 3 2]} actualTwo 3=none ∧
    portion {paidTwo with returns:=[{Test.transfer 1 3 1 with uid:=101}]} actualTwo 3=none := by
  repeat' first | apply And.intro | rfl

def weight (i : Person) := if i=2 then 2 else if i=3 then 3 else 7
def first := Test.transfer 1 2 11 3
def last := Test.transfer 2 4 18 3
def paid84 : Case :=
  ⟨triple,signed triple,⟨4,0⟩,⟨4,1⟩,⟨5,2⟩,3,[line 1 3 2 84],[first,last],weight⟩
def record := Posting.allocated none (splitOne triple.parts)
def due84 (c : Case) (i := 2) := portion c record i

theorem current :
    due84 paid84 2=some (0,36,12) ∧ due84 paid84 3=some (252,0,12) ∧
    due84 paid84 4=some (0,372,12) ∧
    due84 {paid84 with cut:=⟨5,1⟩} 4=some (0,588,12) ∧
    due84 {paid84 with cut:=⟨4,1⟩} 2=some (0,168,12) ∧
    due84 {paid84 with returns:=[first,last,Test.transfer 3 2 3 3],cut:=⟨5,3⟩}=some (0,0,12) ∧
    due84 {paid84 with returns:=[first,last,Test.transfer 3 2 4 3],cut:=⟨5,3⟩}=none := by
  repeat' first | apply And.intro | rfl

theorem strict :
    due84 {paid84 with returns:=[{first with uid:=101},last]}=none ∧
    due84 {paid84 with returns:=[{first with time:=⟨4,1⟩},last]}=none ∧
    due84 {paid84 with returns:=[first,first]}=none ∧
    due84 {paid84 with returns:=[Test.transfer 1 2 11 4,last]}=none ∧
    due84 {paid84 with bank:=[line 1 4 2 84]}=none ∧
    due84 {paid84 with bank:=[line 1 3 2 84 false]}=none ∧
    due84 {paid84 with bank:=[line 1 3 2 84 true 4]}=none ∧
    due84 {paid84 with bank:=[line 1 3 2 83]}=none ∧
    portion {paid84 with bank:=[line 1 3 2 83]}
      (.allocated none (splitOne [⟨2,13⟩,⟨3,31⟩,⟨4,39⟩])) 2=none ∧
    due84 {paid84 with weight:=fun _ => 0}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Account.Refund.Check
