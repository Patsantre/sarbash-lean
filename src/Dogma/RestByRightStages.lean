import Dogma.RestByRightTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000
namespace Dogma.Substitute.Receipt.RestByRight.Stages
open Tests
open Closing.Tests (deal independent old)

def fraction (n : Nat) := history (p80 n [7,9]) (some ⟨part deal 26,transfer.trace⟩) [seven,nine]
def half := fraction 26
def see (h : History) (t : Moment) := (run h clear t).map fun d =>
  (d.concluded,d.book.debts.map (·.units),d.book.asset.map (·.b.units),d.acquired.map (·.b.units),d.goods)
theorem lastThing :
    see half due = some (none,[80,16],some 27,some 26,[7]) ∧
    see half last = some (some last,[16],some 27,some 26,[7,9]) ∧
    see {half with hands:=[nine,seven]} last = see half last ∧
    see {half with pact:=p80 27 [7,9]} last = none ∧
    see (fraction 27) last = some (none,[80,16],some 27,some 26,[7,9]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Substitute.Receipt.RestByRight.Stages
