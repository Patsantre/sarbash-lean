import Dogma.ReadingReceiptTests
import Dogma.ReadingRestored
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.Pathway.Cash.Check
open Life Life.Ledger Mixed Revision Integrated Common

set_option maxRecDepth 35000
open Pilot Pathway.Tests
def right (rs : List Pathway.Step) (plan := receiptOnly) (input := baseCase) :=
  let ans := Public.evaluate (.pathway input quiet ⟨4,10⟩ plan rs)
  (ans.toList.bind fun d : Dossier => d.versions.bind fun v =>
    v.result.toOption.toList.map fun _ => standing d.basis rs)
def allAtOnce := {one with sum:=2}
def straight := {receive with sum:=2}

theorem examplePair :
    ∃ b, start baseCase quiet=some b ∧ PersonalPair b 2 2 := by
  refine ⟨_,rfl,⟨?_,?_,?_⟩,rfl,rfl,rfl⟩ <;> decide



theorem amounts :
    right [allAtOnce]=[(4,0,-4)] ∧
    right [allAtOnce,payBack]=[(3,0,-3)] ∧
    right [allAtOnce,payBack,again]=[(2,0,-2)] ∧
    right [straight]=[(2,0,-2)] ∧
    right [one,payBack] proportion=[(3,-1,-2)] ∧
    right [act,payBack] filing=[(3,-2,-1)] ∧
    right [act,payBack]=[] ∧
    right [allAtOnce,again,again]=[] ∧
    right [receive] receiptOnly ignorant=[(1,0,-1)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Pathway.Cash.Check
