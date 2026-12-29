import Dogma.TakeoverCompound
import Dogma.TakeoverReleaseTests
set_option autoImplicit false
set_option maxHeartbeats 6600000
namespace Dogma.Assumption.Takeover.Compound.Tests
open Voice
open Voice.Tests (veto agree fixed afterProof)
open Takeover.Tests (early now late)
def agreement (a b : Bool) (xs : List (Page Answer)) : Compound.Record :=
  ⟨fixed,.originalParties,[⟨⟨fixed,1,early⟩,a⟩,⟨⟨fixed,2,now⟩,b⟩],xs,.yes,late,afterProof⟩
def ask (p : Life.Transfer.Priority) (ls : List (Page Answer) := []) (v:=Reading.veto)
    (w:=Word.View.context) (a:=true) (b:=true) :=
  result (agreement a b ls) .signature v w p
theorem drafts :
    ask .unresolved=some (.known []) ∧
    ask .releaseFirst=some (.known [.released]) ∧
    ask .subsidiaryFirst=some (.known [.secondary]) ∧
    ask .unresolved [] .assent=some (.openAnswer .assentMissing) ∧
    ask .unresolved [⟨agree,true⟩] .assent=some (.known []) ∧
    ask .releaseFirst [⟨agree,true⟩] .assent=some (.known [.released]) ∧
    ask .releaseFirst [⟨agree,false⟩] .assent=some (.openAnswer .assentMissing) ∧
    ask .releaseFirst [⟨veto,true⟩]=some (.known [.secondary]) ∧
    ask .releaseFirst [⟨veto,false⟩]=some (.known [.released]) ∧
    ask .unresolved [⟨veto,true⟩] .assent=some (.known [.secondary]) ∧
    ask .releaseFirst [⟨veto,true⟩,⟨agree,true⟩]=some (.openAnswer .conflict) ∧
    ask .releaseFirst [] .veto .context true false=none ∧
    ask .releaseFirst [] .veto .context false true=none ∧
    ask .releaseFirst [] .veto .context false false=none ∧
    ask .releaseFirst [] .veto .inclusive=some (.known []) ∧
    ask .subsidiaryFirst [] .veto .exclusive=some (.known []) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Compound.Tests
