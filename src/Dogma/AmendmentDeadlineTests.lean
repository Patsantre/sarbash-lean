import Dogma.AmendmentDeadline
import Dogma.AmendmentKindTests
set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind.Deadline.Tests
open AmendmentKind.Tests (strict period atTime eventAt newTerm fact quit reroute)
def result (w : Window) (x : Case) := read strict (equalCopies x w)
def event (t : Moment) := eventAt (period 12) t
def change : Option Effect := some (.revised (newTerm 12))
def ready := event ⟨5,2⟩

theorem boundaries :
    result .beforeLetter (event ⟨5,0⟩)=change ∧
    result .beforeLetter ready=none ∧
    result .beforeExpiry ready=change ∧
    result .throughExpiry ready=change ∧
    result .throughExpiry (atTime ready ⟨6,9⟩)=none ∧
    result .beforeExpiry (event ⟨6,9⟩)=change ∧
    result .beforeExpiry (event ⟨7,0⟩)=none ∧
    result .throughExpiry (event ⟨7,0⟩)=change ∧
    result .throughExpiry (atTime (event ⟨7,1⟩) ⟨8,0⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem separate :
    read strict ⟨ready,.beforeLetter,.throughExpiry,.throughExpiry⟩=none ∧
    read strict ⟨ready,.throughExpiry,.throughExpiry,.beforeLetter⟩=none ∧
    result .throughExpiry {ready with events:=[]}=none ∧
    result .throughExpiry {ready with events:=[{fact with what:=(20,77)}]}=none ∧
    result .throughExpiry {ready with events:=[{fact with deal:=8}]}=none ∧
    result .throughExpiry {ready with events:=[{fact with what:=(10,76)}]}=none ∧
    result .throughExpiry {ready with events:=[{fact with uid:=9}]}=none ∧
    result .throughExpiry {ready with mailbox:=[]}=none ∧
    result .throughExpiry (reroute ready ⟨20,10,.alter⟩)=none ∧
    result .throughExpiry (eventAt (period 13) ⟨5,2⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem refusal :
    result .beforeLetter (eventAt quit ⟨5,2⟩)=none ∧
    result .beforeExpiry (eventAt quit ⟨5,2⟩)=some (.refused 7 9) ∧
    result .beforeExpiry (eventAt quit ⟨7,0⟩)=none ∧
    result .throughExpiry (eventAt quit ⟨7,0⟩)=some (.refused 7 9) ∧
    result .throughExpiry (atTime (eventAt quit ⟨7,1⟩) ⟨8,0⟩)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Unilateral.AmendmentKind.Deadline.Tests
