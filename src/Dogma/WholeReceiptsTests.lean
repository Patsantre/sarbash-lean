import Dogma.WholeReceipts
import Dogma.BatchCases
import Dogma.PackageTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 21000
namespace Dogma.Exchange.Batch.Whole.Tests
open Batch.Trials (sale cut)
def ten := {sale 10 3 with divisiblePrice:=false}
def piece (n p : Nat) := sent ten.lot n (10+p) ⟨2,p⟩
def cash (n p : Nat) := sent ten.cash n (20+p) ⟨2,p⟩
def two := [piece 9 1,piece 1 2]
def full := priceClaim ten 30
def readPrice (xs : Entries) (t := cut) (r : Rule := {}) (x := full) :=
  sue .accepted ten r xs t {} x none

theorem receipt :
    Batch.sue .accepted ten {} two cut {} full none=none ∧
    Package.court .accepted (Package.stated ten) {} two cut {} full=none ∧
    court .accepted (Package.stated ten) {} two cut {} full=some .pass ∧
    readPrice two ⟨2,1⟩=some .insufficient ∧ readPrice two ⟨2,2⟩=some .pass ∧
    readPrice [piece 10 2]=readPrice two ∧ readPrice [piece 1 1,piece 9 2]=some .pass ∧
    readPrice [piece 3 1,piece 3 2,piece 4 3]=some .pass ∧
    readPrice two cut {} (priceClaim ten 29)=none ∧
    readPrice (two ++ [cash 7 3])=some .amount ∧
    readPrice (two ++ [cash 7 3]) cut {} (priceClaim ten 23)=some .pass ∧
    readPrice (two ++ [cash 7 3]) cut {} (priceClaim ten 22)=none := by
  repeat' first | apply And.intro | rfl
theorem reverse :
    sue .accepted ten {} [cash 20 1,cash 10 2] cut {} (goodsClaim ten 10) none=some .pass ∧
    sue .accepted ten {} [cash 20 1,cash 10 2] ⟨2,1⟩ {} (goodsClaim ten 10) none=some .insufficient ∧
    sue .accepted {ten with supply:={ten.supply with together:=true}} {} two cut {} full none=none ∧
    readPrice [piece 9 1,piece 2 2]=none ∧
    readPrice two cut {} {full with key:=99}=some .wrongParty ∧
    readPrice two cut {} {full with fromPerson:=99}=some .wrongParty ∧
    readPrice two cut {} {full with against:=99}=some .wrongParty ∧
    readPrice two cut {} {full with deal:=99}=some .wrongParty ∧
    readPrice [piece 9 1] cut {agreed:=some true}=some .pass ∧
    readPrice [piece 9 1] cut {agreed:=some true,special:=some false}=some .insufficient := by
  repeat' first | apply And.intro | rfl

def pending (v : Barrier) (p : Bool) :=
  sue v ten {} [piece 9 1] cut {pending:=some (piece 1 2),physicallyTransferred:=p} full none

theorem offer :
    pending .accepted true=some .insufficient ∧ pending .handed true=some .pass ∧
    pending .handed false=some .insufficient ∧ pending .tender false=some .pass ∧
    pending .tender true=some .pass := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Batch.Whole.Tests
