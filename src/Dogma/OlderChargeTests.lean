import Dogma.OlderChargeProof
import Dogma.DueInterestTests
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4400000
namespace Dogma.Cession.MovedAccrual.OlderCharge.Tests
open DueInterest.Tests (past old)
open MovedAccrual.Tests (late keep)

def pause (k : Nat) : Hearing :=
  {old with obstacle:={old.obstacle with start:=⟨20,k⟩,untilTime:=some ⟨20,6⟩}}
def payment (i k n : Nat) : Item Delivery := ⟨i,17,⟨20,k⟩,⟨13,2,3,.money 1,n⟩⟩
def cash := payment 78 3 2
def book (xs : List (Item Delivery)) : Statement := ⟨late,xs,.yes,.yes⟩
def view (s : Statement) (x:=past) (k:=3) :=
  (evaluate .includingDue x (pause k) s).map fun r =>
    (r.details.acquired.b.units,r.details.period.sanction.units,
     r.details.transfer.sanction.units,r.balance.openAmount,r.balance.extra,
     r.allRights.map (fun a => (a.term.key,a.holder,a.amount)))

def base : List (Nat × Nat × Option Nat) := [(11,6,none),(12,6,none)]
def plus (n : Nat) := base ++ [(13,6,some n)]

theorem between :
    view (book []) = some (90,6,0,6,0,plus 6) ∧
    view (book []) past 2 = some (90,0,0,0,0,base) ∧
    view (book [cash]) = some (90,6,0,4,0,plus 4) ∧
    view (book [cash,payment 79 4 4]) = some (90,6,0,0,0,base) ∧
    view (book [cash,payment 79 4 5]) = some (90,6,0,0,1,base) ∧
    view (book [cash]) {past with liability:=keep past.liability} =
      some (90,6,0,4,0,base) := by
  repeat' first | apply And.intro | rfl

theorem fences :
    view (book [cash,cash]) = none ∧
    view (book [cash,payment 78 4 2]) = none ∧
    view (book [cash,payment 79 3 2]) = none ∧
    view (book [payment 71 3 2]) = none ∧
    view (book [payment 78 2 2]) = none ∧
    view (book [payment 78 5 2]) = none ∧
    view (book [{cash with what:={cash.what with recipient:=6}}]) = none ∧
    view (book [{cash with what:={cash.what with forKey:=7}}]) = none ∧
    view (book [{cash with deal:=18}]) = none ∧
    view {book [] with complete:=.unknown} = none ∧
    view {book [] with unchanged:=.unknown} = none ∧
    view {book [] with ended:=⟨20,5⟩} = none ∧
    view (book []) past 6 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.MovedAccrual.OlderCharge.Tests
