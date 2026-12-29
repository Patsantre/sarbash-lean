import Dogma.TeamAllocationAll
import Dogma.TeamCashTests
import Dogma.TeamVersionTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
namespace Dogma.Personal.Team.Book.Account.Allocation.Tests
open Cases Account.Tests
def two : Form := ⟨⟨loan 7 2,[2,3],75⟩,[⟨2,1⟩,⟨3,1⟩],false,.silent⟩
def splitOne (zs : List Part) : Sheet := fun k => if k=101 then some zs else none
def one := line 1 2 2 2
def left := line 1 2 2 1
def right := line 2 2 3 1
def request (xs : List Line) (b : Sheet := splitOne two.parts) (v := two) (who := 3)
    (pos := 6) := run v (signed v) ⟨4,0⟩ ⟨4,pos⟩ [who] xs none b
def limited := {two with limited:=true}
def triple := {Edition.Tests.note with limited:=false}

theorem minimum :
    request []=some 2 ∧ request [one] single=none ∧ request [one]=some 0 ∧
    request [one] (splitOne two.parts.reverse)=some 0 ∧
    request [left,right] single=some 0 ∧ request [left,right] single two 3 1=some 1 ∧
    request [line 1 2 2 2 false]=some 2 ∧
    request [one] (splitOne two.parts) two 2 0=some 2 ∧
    request [one] (splitOne two.parts) two 2 1=some 0 := by
  repeat' first | apply And.intro | rfl

theorem distinct :
    request [one,right]=none ∧ request [one,one]=none ∧
    request [left,{right with uid:=101}] single=none ∧
    request [left,{right with time:=left.time}] single=none ∧
    request [one] (splitOne [])=none ∧ request [one] (splitOne [⟨2,1⟩])=none ∧
    request [one] (splitOne [⟨2,1⟩,⟨2,1⟩])=none ∧
    request [one] (splitOne [⟨2,1⟩,⟨3,2⟩])=none ∧
    request [one] (splitOne [⟨2,1⟩,⟨7,1⟩])=none ∧
    request [one] (splitOne [⟨2,2⟩,⟨3,0⟩])=none ∧
    request [one] (splitOne [⟨3,2⟩])=none ∧
    request [line 1 2 2 2 true 4]=none ∧ request [line 1 8 2 2]=none := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    request [one] (splitOne two.parts) limited=none ∧
    request [line 1 0 2 2] (splitOne two.parts) limited=some 0 ∧
    request [line 1 2 2 1] single limited=some 1 ∧
    request [line 1 3 3 45] (splitOne [⟨3,27⟩,⟨4,18⟩]) triple=some 39 ∧
    request [line 1 3 3 45] (splitOne [⟨3,32⟩,⟨4,13⟩]) triple=none ∧
    request [line 1 3 3 45,line 2 2 3 4]
      (splitOne [⟨3,27⟩,⟨4,18⟩]) triple=some 35 ∧
    request [line 1 3 3 45,line 2 2 3 5]
      (splitOne [⟨3,27⟩,⟨4,18⟩]) triple=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.Allocation.Tests
