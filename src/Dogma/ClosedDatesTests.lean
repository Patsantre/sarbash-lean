import Dogma.ClosedDates
import Dogma.ClosedAccountTests
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000
namespace Dogma.Redress.ForcedUse.Bank.Tests
def onWay := {deal with opened:=⟨3,1⟩}
def waiting := {onWay with paid:=none}
def laterStill := {waiting with opened:=⟨3,4⟩}
def daysOfUse (x : Loan) (p : Nat) :=
  fee .impossible x (fun i => ⟨i,p⟩) (fun _ => some 1) 1 3

theorem crossing :
    trace waiting 3 1=some (false,false) ∧ trace waiting 3 2=some (true,true) ∧
    daysOfUse waiting 2=some 100 ∧ daysOfUse onWay 1=some 0 ∧ daysOfUse onWay 2=some 100 ∧
    daysOfUse onWay 3=some 60 ∧ trace onWay 3 3 39=some (false,false) ∧
    trace onWay 3 3 40=some (true,true) ∧
    trace {onWay with terms:=.onReceipt} 3 2=some (true,true) ∧
    trace {waiting with terms:=.onSending} 3 2=some (false,false) ∧
    daysOfUse {onWay with terms:=.onSending} 3=none ∧
    trace laterStill 3 3=some (false,false) ∧ trace laterStill 3 4=some (true,true) ∧
    trace {laterStill with terms:=.onReceipt} 3 4=some (false,false) ∧
    trace {laterStill with paid:=some forty} 3 4=none := by
  repeat' first | apply And.intro | rfl

def beforeDue := {waiting with closed:=⟨0,5⟩}
def rightAway := {beforeDue with early:=some ⟨0,6⟩}
theorem starts :
    trace beforeDue 0 4=some (true,false) ∧
    trace beforeDue 0 8=some (true,false) ∧ trace beforeDue 0 9=some (false,false) ∧
    trace {beforeDue with closed:=⟨0,9⟩} 0 9=some (false,false) ∧
    trace rightAway 0 5=some (true,false) ∧ trace rightAway 0 6=some (false,false) ∧
    trace {rightAway with early:=some ⟨1,0⟩} 1 0=none ∧
    trace {rightAway with funds:={rightAway.funds with amount:=99}} 0 6=some (true,false) ∧
    trace {onWay with paid:=some {forty with uid:=received.uid}} 3 3=none ∧
    trace {onWay with paid:=some {forty with time:=received.time}} 3 3=none ∧
    trace {onWay with paid:=some {forty with time:=received.time},cut:=⟨3,1⟩} 3 1=some (false,false) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.ForcedUse.Bank.Tests
