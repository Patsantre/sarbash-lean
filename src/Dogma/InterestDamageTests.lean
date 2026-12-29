import Dogma.InterestDamage
import Dogma.InterestWindowTests
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000
namespace Dogma.Overdue.Period.Damage.Tests
open Period.Tests (send yearly one)
open Overdue.Trials (debt responsible)
def trial := send 12 5000
def loss (n : Nat) : Redress.Loss := ⟨8,1,2,5,4,⟨4,0⟩,true,9,n⟩
def record (n : Nat) : Proof := ⟨debt,trial.start,22,loss n,⟨4,2⟩⟩
def view (p : Option Proof) (v := Overlap.LossView.offset) (f := yearly) :=
  recover v trial responsible f 365 (fun _ => 365) p
def result (n : Nat) (v := Overlap.LossView.offset) := view (some (record n)) v
def apart (d : Redress.Loss) := view (some {record 151 with loss:=d})
def feeOnly := some (Result.mk 150 none)
theorem interval :
    view none=feeOnly ∧ result 149=some ⟨150,some 0⟩ ∧
    result 150=some ⟨150,some 0⟩ ∧ result 151=some ⟨150,some 1⟩ ∧
    result 149 .cap=some ⟨149,some 0⟩ ∧ result 150 .cap=result 150 ∧
    result 151 .cap=result 151 ∧ result 151 .punitive=some ⟨150,some 151⟩ ∧
    view (some (record 151)) .offset one=none := by
  repeat' first | apply And.intro | rfl

theorem identity :
    apart {loss 151 with linked:=false}=feeOnly ∧ apart {loss 151 with victim:=4}=feeOnly ∧
    apart {loss 151 with obligation:=7}=feeOnly ∧ apart {loss 151 with currency:=7}=feeOnly ∧
    apart {loss 151 with atTime:=⟨3,11⟩}=feeOnly ∧
    apart {loss 151 with atTime:=⟨4,3⟩}=feeOnly ∧
    view (some {record 151 with known:=⟨5,10⟩})=feeOnly ∧
    view (some {record 151 with stamp:=⟨3,13⟩})=feeOnly ∧
    view (some {record 151 with finding:=23})=feeOnly ∧
    view (some {record 151 with origin:={debt with units:=5000}})=feeOnly := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Damage.Tests
