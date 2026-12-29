import Dogma.PartialDestinationTests
import Dogma.PartialDestinationBand
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Personal.Cash.PartialDestination.Tests
open Destination
def extra (n : Nat) := withCash (plusTen 3) n

def viewBand (n x : Nat) (swap := false) :=
  let i := extra n
  let q := if swap then {i with debts:=i.debts.reverse} else i
  (Band.option q x).map fun p =>
    (p.first.entry.bond.key,p.first.received,p.second.entry.bond.key,p.second.received,p.remaining)

theorem options :
    observe (extra 45) .article .absent=some ((0,0,0,45,some .partialTie),69,1) ∧
    observe (extra 45) .context .absent=some ((0,36,9,0,none),69,1) ∧
    viewBand 45 4=none ∧ viewBand 45 5=some (9,5,8,40,0) ∧
    viewBand 45 40 true=some (8,40,9,5,0) ∧ viewBand 45 9=some (9,9,8,36,0) ∧
    viewBand 45 10=some (9,10,8,35,0) ∧ viewBand 45 11=none := by
  repeat' first | apply And.intro | rfl

theorem carry :
    observe (extra 49) .context .absent=some ((0,0,0,49,some .fraction),69,1) ∧
    viewBand 49 9=some (9,9,8,40,0) ∧ viewBand 49 10=some (9,10,8,39,0) ∧
    observe (extra 50) .article .absent=some ((0,0,0,50,some .partialTie),69,1) ∧
    viewBand 50 9=none ∧ viewBand 50 10=some (9,10,8,40,0) ∧
    viewBand 51 10=some (9,10,8,40,1) ∧
    observe (extra 51) .context .absent=some ((1,40,10,0,none),69,0) := by
  repeat' first | apply And.intro | rfl

theorem exact49 (x : Nat) :
    (∃ y z, Band.Maximal 49 10 40 x y z) ↔ x=9 ∨ x=10 := by
  rw [Band.anyAmount]
  simp [Band.low,Band.high]
  omega

theorem all45 (x : Nat) :
    (∃ y z, Band.Maximal 45 10 40 x y z) ↔ 5≤x ∧ x≤10 := by
  rw [Band.anyAmount]; rfl

end Dogma.Personal.Cash.PartialDestination.Tests
