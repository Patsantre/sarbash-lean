import Dogma.PacketVerdictTests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10800000
namespace Dogma.Guarantee.PacketVerdict.Tests
open Recourse.Inside.Copy.Inventory.Tests (just40)

def permitFor (n : Nat) := {just40 with permit:={just40.permit with amount:=n}}
def double (n : Nat) := fixed {restored with grants:=[just40,permitFor n,permitFor n]}

theorem oneShort :
    determined (double 99)=true ∧ determined (double 100)=true ∧
    stable (double 99) .principal held=none ∧
    stable (double 100) .principal held=some 0 ∧
    stable (double 100) .principal together=none ∧
    settle {wrongContents with grants:=[just40,permitFor 99,permitFor 99]} .principal =
      some ⟨99,1⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.PacketVerdict.Tests
