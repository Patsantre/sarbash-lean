import Dogma.GuaranteeOwnFacts
import Dogma.GuaranteePleaTests
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Guarantee.Autonomy.Pleas.Scope.Trial
open Example

def probe (d : Certificate.Paper) (xs : List Plea) :=
  inspect d xs 3 [Issuance.sealed d] .yes Intake.sent ⟨3,2⟩

theorem missing :
    Example.test own []=some [(false,60)] ∧
    probe own []=some (true,[(false,60),(true,0)]) ∧
    probe own [denied]=some (true,[(false,60)]) ∧
    probe own [breach]=some (true,[(true,0)]) ∧
    probe original [breach,other]=some (true,[(false,60)]) ∧
    probe own [other,unclear]=some (true,[(false,60),(true,0)]) ∧
    probe own [other,denied,breach]=some (false,[]) ∧
    inspect own [denied] 3 [Issuance.sealed original] .yes Intake.sent ⟨3,2⟩=none := by
  repeat' first | apply And.intro | rfl

def twice : Certificate.Paper := ⟨{own.text with requiredFacts:=[19,20,19]},none⟩
def disputed := {other with failure:=.no}
theorem outside :
    Example.test own [other,disputed,denied]=some [] ∧
    probe own [other,disputed,denied]=some (false,[(false,60)]) ∧
    probe own [other,disputed,breach]=some (false,[(true,0)]) ∧
    probe twice [other,disputed,denied]=some (false,[]) ∧
    probe twice [denied]=some (true,[(false,60),(true,0)]) ∧
    probe twice [disputed,denied]=some (true,[(false,60)]) ∧
    probe twice [other,denied]=some (true,[(true,0)]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Autonomy.Pleas.Scope.Trial
