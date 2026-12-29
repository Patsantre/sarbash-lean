import Dogma.TakeoverSilenceTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8100000
namespace Dogma.Assumption.Takeover.Silence.Tests

def lastSlot (t : Moment) := put ban 19 .registered t

theorem oneStep :
    report (lastSlot ⟨8,0⟩) = some (some 19,.ok .registered) ∧
    report (lastSlot ⟨8,1⟩) = some (some 19,.ok .protectedThirdParty) ∧
    redirect (lastSlot ⟨8,0⟩) = redirect (lastSlot ⟨8,1⟩) ∧
    redirect (lastSlot ⟨8,1⟩) = some (⟨3,0⟩,shifted) ∧
    report (Flip.all (lastSlot ⟨8,1⟩)) = report (lastSlot ⟨8,1⟩) ∧
    redirect (Flip.all (lastSlot ⟨8,1⟩))=some (⟨3,0⟩,{shifted with conduct:=.doAct}) := by
  repeat' first | apply And.intro | rfl

theorem mixedBooks :
    let both := {other with book:={other.book with entries:=other.book.entries ++ full.book.entries}}
    report both=some (some 19,.ok .registered) ∧
    report {both with book:={both.book with rule:=⟨some 19,none,.differentRegistry 18⟩}}=
      some (some 18,.ok .registered) ∧
    report {both with messages:=[]}=some (some 19,.ok .noTransfer) ∧
    redirect {both with messages:=[]}=none ∧
    redirect both=some (⟨3,0⟩,shifted) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Silence.Tests
