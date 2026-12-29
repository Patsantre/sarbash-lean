import Dogma.GuaranteeDiscoveryTests
import Dogma.GuaranteePayClockTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
namespace Dogma.Guarantee.Pause.DateChecks
open Scrutiny.Trial (wrong review)
def zero (d i n : Nat) := {wrong with paid:=[Ledger.money 99 d i 8 n],release:=some ⟨17,3⟩}
def found (d i n : Nat) := review ⟨17,2⟩ .discovered (zero d i n)
theorem money :
    found 17 1 0=true ∧ found 17 1 1=false ∧ found 11 3 0=true ∧ found 11 3 1=false ∧
    found 17 4 9=true ∧
    review ⟨17,2⟩ .discovered {wrong with start:=⟨17,1⟩}=false := by
  repeat' first | apply And.intro | rfl
open Review.Parcel.Trial (view fromLetter)
def part (a : Option Bool) :=
  let p := {Call.act with conforms:=a}
  let f := {Call.amended with main:={Call.sheet with annexes:=[p,Call.explanation]}}
  {Review.Parcel.Trial.x with f:=f}
theorem letter :
    view (part none)=some fromLetter ∧ view (part (some false))=some fromLetter ∧
    view (part (some true))=some fromLetter ∧
    view (part none) .required=none ∧ view (part (some false)) .required=none ∧
    view (part (some true)) .required=some fromLetter ∧
    view {part none with f:={Call.file with main:={Call.sheet with inventoryKnown:=false}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.DateChecks
