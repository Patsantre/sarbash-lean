import Dogma.CeilingReplyTransfers
import Dogma.CeilingReplyTests

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Ceiling.Reply.Transfers.Extra
open Reply.Tests

def piece (key n p : Nat) := Ledger.money key 20 p 8 n
def bill := {receipt with transfer:=piece 510 71 2}
def bill2 := {receipt with transfer:=piece 511 60 3}
def data := view (no doc)
def cut := Moment.mk 20 5
def test (xs : List Event) := account data small bill cut xs

theorem finalUnit :
    collected data small bill cut = some (130,71) ∧
    collected data small bill2 cut = some (130,60) ∧
    test [bill2.transfer] = none ∧
    test [piece 511 58 3] = some (130,129,1) ∧
    test [piece 511 58 3,piece 512 1 4] = some (130,130,0) ∧
    test [piece 511 58 3,piece 512 2 4] = none := by
  repeat' first | apply And.intro | rfl

theorem invalid :
    test [piece 510 1 3] = none ∧
    test [piece 511 58 3,piece 511 1 4] = none ∧
    test [piece 511 58 3,piece 512 1 3] = none ∧
    test [piece 511 58 4,piece 512 1 3] = none ∧
    test [piece 511 58 3,piece 512 1 6] = none ∧
    test [Ledger.money 511 20 3 9 1] = none ∧
    account (view {no doc with paid:=[piece 511 1 3]}) small bill cut [piece 511 1 3] = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Ceiling.Reply.Transfers.Extra
