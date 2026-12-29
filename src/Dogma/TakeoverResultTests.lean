import Dogma.TakeoverResult
import Dogma.TakeoverCopies
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace Dogma.Assumption.Takeover.Compound.Tests
open Voice
open Voice.Tests (known veto copy consent agree)
open Takeover.Tests (late)
open Life.Transfer (Priority)

def openMail (xs : List Answer) : Compound.Record :=
  {agreement true true (xs.map fun x => ⟨x,true⟩) with seen:=late}
def check (xs : List Answer) (v:=Reading.veto) (p:=Priority.subsidiaryFirst)
    (w:=Word.View.context) := decision (openMail xs) .signature v w p

theorem contingency :
    result (openMail [veto]) .signature .veto .context .subsidiaryFirst=some (.openAnswer .uncertain) ∧
    check [veto]=some (.known [.secondary]) ∧
    check [veto] .assent=some (.openAnswer .uncertain) ∧
    check [veto] .veto .releaseFirst=some (.openAnswer .uncertain) ∧
    check [veto] .veto .unresolved=some (.openAnswer .uncertain) ∧
    check [veto] .veto .subsidiaryFirst .inclusive=some (.known []) ∧
    check [agree] .veto .releaseFirst=some (.known [.released]) ∧
    check [veto,agree]=some (.openAnswer .uncertain) ∧
    check [known,copy] .assent .releaseFirst=some (.known [.secondary]) ∧
    check [known,agree]=some (.openAnswer .uncertain) ∧
    check [known,consent]=some (.openAnswer .conflict) ∧
    decision {openMail [veto] with complete:=.unknown} .signature .veto .context
      .subsidiaryFirst=some (.openAnswer .uncertain) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Compound.Tests
