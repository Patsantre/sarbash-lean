import Dogma.ReplaceDifference
import Dogma.ReplaceUnitsTests
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
namespace Dogma.Injury.Replace.Units.Tests
open Replace.Trials (newPrice newDeal r)
def alternativeCost (f : File) (v : Request) (w : Access) (p : Nat) :=
  (select f v w [newPrice 7 p] none).map Report.additional
def alt (n : Nat) (w : Access) := alternativeCost (file [first]) r w n

theorem samePrice :
    alt 0 (buy 3 0)=[0] ∧ alt 0 .absent=[0] ∧
    alt 7 (buy 3 7)=[0] ∧ alt 7 .absent=[0] ∧ gap .seller 24 21 0=3 ∧
    alt 8 (buy 3 8)=[0] ∧ alt 8 .absent=[0] ∧
    alt 9 (buy 3 9)=[3] ∧ alt 9 .absent=[3] ∧
    alt 11 (buy 3 11)=[9] ∧ alt 11 .absent=[9] ∧
    alt 10 (buy 3 11)=[9] ∧ alt 10 .absent=[6] ∧ alt 11 .uncertain=[] := by
  repeat' first | apply And.intro | rfl

def missing := {(file [first]) with original:={four with caused:=.unknown}}
def early : Access := .agreed {newDeal with qty:=3,agreed:=⟨8,1⟩}
theorem reading :
    alternativeCost missing r .absent 11=[] ∧
    alternativeCost missing {r with context:=.isolated} .absent 11=[9] ∧
    alternativeCost missing {r with context:=.isolated} (buy 3) 11=[] ∧
    alt 11 early=[] ∧ alternativeCost (file [first]) {r with time:=.fromBreach} early 11=[9] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Units.Tests
