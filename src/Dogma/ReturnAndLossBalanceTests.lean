import Dogma.ReturnAndLossBalance
import Dogma.ReturnAndLossTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Dogma.Cession.Exchange.ReturnAndLoss.Tests

def difference (i : Inventory) (p := keys) (u := false) :=
  (run i .list p u).map fun s =>
    (incomingTotal i i.b.s.entries,s.net,remainder i p s,unassigned i p i.b.s.entries,
      s.interest.money - s.interest.applied, s.interest.account.extra)

def loose := caseAt (part ++ [wire 93 7 27 4])
def tooMuch := caseAt [back,wire 92 5 26 9]
def spare := caseAt [back,wire 92 5 26 8,wire 93 6 27 1]

theorem sameCash :
    difference (caseAt allPaid)=some (69,0,0,0,0,0) ∧
    difference loose=some (69,4,4,4,0,0) ∧
    difference disputable (route .unknown) false=some (69,4,4,0,4,0) ∧
    difference disputable (route .unknown) true=some (69,0,0,0,0,0) ∧
    difference tooMuch=some (69,2,2,0,0,2) ∧
    difference spare=some (69,2,2,1,0,1) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Exchange.ReturnAndLoss.Tests
