import Dogma.NoticeStandard
import Dogma.NoticeBundleTrials
set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 16500000
namespace Dogma.Repeat.Immediate.Bundle.Standard.Tests
open Trial Check
def answers (ms : List Message) :=
  (assess (Pilot.dossier none (some false)) request (packet ms) Pilot.letter).toOption.map fun z =>
    z.2.2.map fun w => w.rights.regress

def simultaneous := {two with got:=some ⟨⟨4,7⟩,.no⟩}

theorem common :
    answers [one,two]=some [] ∧ answers [two,one]=some [] ∧
    answers [one,simultaneous]=some [] ∧
    answers [other,simultaneous]=some [true] ∧ answers [other,two]=some [true] ∧
    answers [one,unclear]=some [false] ∧ answers [unclear,one]=some [false] ∧
    answers [other,unclear]=some [true,false] ∧
    answers [{other with sent:=⟨⟨3,9⟩,.no⟩},{two with sent:=⟨⟨4,2⟩,.yes⟩}]=some [] ∧
    answers []=some [true] := by
  repeat' first | apply And.intro | rfl

theorem equalTime (t : Moment) :
    consistentAt [(t,true),(t,false)]=false ∧ consistentAt [(t,false),(t,true)]=false := by
  simp [consistentAt,latest,within,Option.any,Moment.through]

end Dogma.Repeat.Immediate.Bundle.Standard.Tests
