import Dogma.ExitInKindTests
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18500
namespace Dogma.ExitInKind.Tests.D2235
open Redress.Release.Sign.Tests (pos)
def two (n : Nat) := {sale with rows:=sale.rows++[refundAt 12 6,refundAt n 7]}



theorem paidBack :
    run (two 18) (accounting 10) (pos 4)=some ⟨stopped,40,.unverified,.no⟩ ∧
    run (two 18) (accounting 10) (pos 5)=some ⟨stopped,40,.due (back 30) ⟨0,30,0⟩,.no⟩ ∧
    run (two 18) (accounting 10) (pos 6)=some ⟨stopped,40,.due (back 30) ⟨12,18,0⟩,.no⟩ ∧
    run (two 18) (accounting 10) (pos 7)=some ⟨stopped,40,.due (back 30) ⟨30,0,0⟩,.no⟩ ∧
    refundTest (accounting 10) (two 17)=some (.due (back 30) ⟨29,1,0⟩) ∧
    refundTest (accounting 10) (two 19)=some (.due (back 30) ⟨30,0,1⟩) ∧
    refundTest (accounting 10) {sale with rows:=sale.rows++[refundAt 12 6,refundAt 12 6]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.ExitInKind.Tests.D2235
