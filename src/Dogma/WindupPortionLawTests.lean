import Dogma.WindupPortionLawProof
import Dogma.WindupPortionTests
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
namespace Dogma.Windup.Portions.Law.Tests
open Portions.Trials (firstPaid start post note sizes)

def transfer (f : File) (n := 4) (p := 6) (named := true) (happened := true) :=
  {f with sale:={f.sale with cause:=.statute named happened p n}}
def amounts (f : File) := (evaluate f).map fun xs =>
  xs.map fun r => (received f r,extinguished r,keptAlive r,unused f r)

theorem prior :
    sizes (transfer firstPaid) = none ∧
    amounts firstPaid = some [(3,3,4,0)] ∧
    amounts (transfer firstPaid) = some [(3,3,4,0)] ∧
    amounts (transfer firstPaid 7) = some [(3,0,7,0)] ∧
    amounts (transfer firstPaid 8) = none ∧
    (evaluate (transfer firstPaid)).map (fun rs => rs.map Answer.initial) =
      (evaluate firstPaid).map (fun rs => rs.map Answer.initial) := by
  repeat' first | apply And.intro | rfl

theorem authority :
    amounts (transfer firstPaid 0) = none ∧
    amounts (transfer firstPaid 4 5) = none ∧
    amounts (transfer firstPaid 4 6 false) = none ∧
    amounts (transfer firstPaid 4 6 true false) = none ∧
    amounts (transfer {firstPaid with allowed:=false}) = none ∧
    amounts (transfer {firstPaid with sale:={firstPaid.sale with known:=none}}) = none ∧
    amounts (transfer {firstPaid with residual:=.unknown}) = none ∧
    amounts (transfer {firstPaid with sale:=start.sale}) = none ∧
    amounts (transfer {firstPaid with sale:={firstPaid.sale with
      move:={firstPaid.sale.move with next:=2}}} 4 2) = none := by
  repeat' first | apply And.intro | rfl

theorem later :
    amounts (transfer (Portions.Trials.post 3 (some 3) [note 1])) = some [(0,6,4,3)] ∧
    amounts (transfer (Portions.Trials.post 3 (some 3) [note 2])) = none ∧
    amounts (transfer (Portions.Trials.post 3 (some 3) [note 3])) = some [(3,6,1,0)] ∧
    amounts (transfer (Portions.Trials.post 3 (some 0) [note 3])) = some [(3,3,4,0)] ∧
    amounts (transfer (Portions.Trials.post 3 none [])) =
      some [(3,6,1,0),(3,5,2,0),(3,4,3,0),(3,3,4,0)] ∧
    amounts (transfer (Portions.Trials.post 6 (some 3) [note 1])) = some [(3,6,1,0)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Windup.Portions.Law.Tests
