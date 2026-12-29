import Dogma.PenaltyAtCut
import Dogma.PenaltyOriginTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
namespace Dogma.Forfeit.Law.File.Advance.AtCut.Tests
open Example (p d c contract law legal)
def early := {p with asOf:=⟨3,0⟩,incident:={p.incident with late:=false,file:={p.incident.file with breach:={p.incident.file.breach with kind:=.none}}}}
def signed (t : Moment) := Founding.consent d {c with time:=t}
def future := signed ⟨3,1⟩
def when (t : Moment) := forecast .madeBefore early (signed t) .delay
def statute := {law with asOf:=⟨3,0⟩}
theorem visibleSignature :
    history .madeBefore early future=true ∧ when ⟨3,1⟩=none ∧
    when ⟨2,0⟩=some contract ∧ when ⟨3,0⟩=some contract ∧
    forecast .madeBefore {early with asOf:=⟨3,1⟩} future .delay=some contract ∧
    forecast .madeBefore early (signed ⟨2,0⟩) .quality=none ∧
    forecast .madeBefore early (.consent d {c with party:=3}) .delay=none ∧
    claim .madeBefore early (signed ⟨2,0⟩)=none ∧
    claim .madeBefore p (signed ⟨2,0⟩)=some contract := by
  repeat' first | apply And.intro | rfl
theorem visibleStatute :
    forecast .madeBefore statute (Example.rule ⟨3,1⟩) .delay=none ∧
    forecast .madeBefore statute (Example.rule ⟨3,0⟩) .delay=some legal ∧
    forecast .inForceBefore statute (Example.rule ⟨3,0⟩) .delay=none ∧
    claim .madeBefore statute (Example.rule ⟨3,0⟩)=none ∧
    claim .madeBefore law (Example.rule ⟨3,0⟩)=some legal := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Law.File.Advance.AtCut.Tests
