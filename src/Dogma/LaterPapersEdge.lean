import Dogma.LaterPapersTests



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
namespace Dogma.Personal.LaterPapers.Tests

def receivedAt (n : Nat) : Input :=
  {agreed with events:=[firstGood,delivered extra 23 ⟨6,n⟩ .courier]}

theorem byOne :
    showAt (receivedAt 2) afterDue .retainLoss = (some [],some (.supplementary,0)) ∧
    showAt (receivedAt 3) afterDue .retainLoss = (some [],some (.supplementary,0)) ∧
    showAt (receivedAt 4) afterDue .retainLoss = (some [],some (.supplementary,6)) ∧
    showAt (receivedAt 4) afterDue .unresolved = (some [],none) ∧
    showAt (receivedAt 4) {afterDue with papers:=[11]} .retainLoss =
      (some [],some (.supplementary,0)) ∧
    showAt (receivedAt 4) {afterDue with papers:=[11,12]} .retainLoss =
      (some [],some (.supplementary,6)) := by
  repeat' first | apply And.intro | rfl

theorem differentGrounds :
    balance base {both with covered:=9} = some 0 ∧
    balance (fixed later) {both with covered:=9} = some 7 ∧
    balance (fixed later) {both with related:=.unknown} = some 7 ∧
    balance base {both with related:=.unknown} = none ∧
    balance {base with recorded:=.unknown} both = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.LaterPapers.Tests
