import Dogma.RepairOutside
import Dogma.RepairPayTests
import Dogma.RepairHistoryTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 3200
namespace Dogma.Redress.Replacement.Repair.Pay.Outside.Tests
open History.Tests (late)
open Actual (u)
open Rights.Tests (bill)
open Pay.Tests (wire)

def part := wire 4 60 0 43
def ask (ys : Items) (t := u 5) :=
  answers .specific (more bill ys) [part] t

theorem neighbor :
    ask []=[(true,⟨80,43,43,37,0⟩)] ∧
    ask [late 84 (u 5) 8]=[(true,⟨80,43,43,37,0⟩)] ∧
    ask [late 84 (u 5) 7]=[] ∧
    ask [late 84 (u 5) 7] (u 4)=[(true,⟨80,43,43,37,0⟩)] ∧
    ask [late 20 (u 5) 8]=[] ∧ ask [late 21 (u 5) 8]=[] ∧
    ask [late 22 (u 5) 8]=[] ∧ ask [late 41 (u 5) 8]=[] ∧
    ask [late 104 (u 5) 8]=[] ∧
    ask [late 84 (u 5) 8,late 84 (u 6) 9] (u 6)=[] ∧
    ask [late 84 (u 5) 8,late 85 (u 4) 9]=[] := by
  repeat' first | apply And.intro | rfl

def endgame (a : Nat) :=
  answers .specific (more bill [late 84 (u 5) 8])
    [part,wire 6 61 45 35,wire 7 60 a 2] (u 7)

theorem two :
    endgame 43=[(true,⟨80,80,80,0,0⟩)] ∧
    endgame 44=[(true,⟨80,80,79,1,1⟩)] ∧
    endgame 45=[(true,⟨80,80,78,2,2⟩)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Pay.Outside.Tests
