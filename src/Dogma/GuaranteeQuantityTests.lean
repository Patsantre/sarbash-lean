import Dogma.GuaranteeQuantity
import Dogma.GuaranteeCounterDayTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Guarantee.Autonomy.Counter.Day.Quantity.Trial
def x := {Day.Tests.ask with own:={Counter.Trial.right with b:={Counter.Trial.right.b with units:=11}}, pact:={Day.Tests.ask.pact with quantity:=20}}
def probe (v : View) (n : Nat) (w := Read.explanation) (y : File := x) :=
  Quantity.check v w y [⟨Counter.Trial.approve,{y.pact with quantity:=n}⟩] Day.Tests.t .lapse
def same : Option Offset.Bal := some ⟨100,11,0,0⟩
theorem portion :
    probe .contract 20=some ⟨93,4,0,7⟩ ∧ probe .contract 11=same ∧
    probe .share 20=same ∧ probe .share 11=some ⟨93,4,0,7⟩ ∧
    probe .share 10=same ∧ probe .exact 20=none ∧
    probe .exact 11 .explanation Day.Tests.ask=some ⟨93,4,0,7⟩ ∧
    probe .share 11 .quoted=same ∧ probe .contract 20 .quoted=same := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Autonomy.Counter.Day.Quantity.Trial
