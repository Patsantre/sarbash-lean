import Dogma.PriorNoticeTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Dogma.PriorNotice.Once
open Assumption.Takeover Secondary PriorNotice.Tests
open Secondary.Triangle hiding paid
open Assumption.Takeover.Tests (simple)
open Assumption.Takeover.Return.Tests (paid letters joined)
open Assumption.Takeover.Order.Tests (law)
def more := {paid with before := [Secondary.Triangle.Tests.paidMain 16]}
def face (n : Nat) (f : Notice.File) (t : Moment) :=
  defend simple (law []) .paid more f source (filing n) {right with asOf:=t}
theorem net :
    ask 44 source more = some (.ordinary (.within 44)) ∧
    ask 45 source more = some (.ordinary (.excess 44 1)) ∧
    face 44 letters ⟨9,4⟩ = some (.ordinary (some (.defence .yes))) ∧
    face 44 (joined 3) ⟨9,4⟩ = some (.ordinary (some (.defence .no))) ∧
    face 45 letters ⟨9,4⟩ = some (.ordinary none) ∧
    face 44 letters ⟨9,5⟩ = none := by
  repeat' first | apply And.intro | rfl
end Dogma.PriorNotice.Once
