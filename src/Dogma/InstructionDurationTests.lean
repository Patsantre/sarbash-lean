import Dogma.InstructionDuration
import Dogma.PersonalInstructionTests
set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction.Duration.Trials
open PersonalOffer PersonalInstruction.Tests

def endDate (g : Grant) := {g with untilTime:={base.offered with pos:=base.offered.pos+1}}
def gap : File := {base with grants:=[paper,endDate {paper with start:=base.offered}]}
def short : File := {base with grants:=[{paper with untilTime:=base.offered}]}
def extended : File := {base with grants:=[endDate paper]}
def noted (f : File) :=
  let z := Tests.refused f
  (read z,read (applyTo .throughOffer z))

theorem twoDifferent :
    empowered gap order.time=true ∧ empowered gap gap.offered=true ∧
    (applyTo .throughOffer gap).grants.length=1 ∧
    (applyTo .throughOffer gap).frame.directions=[order] ∧
    noted gap=(wrongful gap,lawful gap) ∧
    noted allowed=(wrongful allowed,lawful allowed) ∧
    noted short=(wrongful short,lawful short) ∧
    noted extended=(wrongful extended,wrongful extended) := by
  repeat' first | apply And.intro | rfl

theorem unaffected :
    noted strict=(lawful strict,lawful strict) ∧
    noted urgent=(wrongful urgent,wrongful urgent) ∧
    noted byDeadline=(lawful byDeadline,lawful byDeadline) ∧
    read (applyTo .throughOffer (received gap))=paid ∧ read (received gap)=paid := by
  repeat' first | apply And.intro | rfl

theorem witnesses : Entrusted gap gap.offered ∧ ¬BothTimes gap := by
  exact ⟨(entrusted_iff ..).mp rfl,fun h => Bool.false_ne_true
    ((entrusted_iff ..).mpr ((span_iff ..).mpr h))⟩

end Dogma.Foreign.PersonalInstruction.Duration.Trials
