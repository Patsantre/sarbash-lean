import Dogma.PenaltyMeasure
import Dogma.PenaltyOriginTests
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Forfeit.Value.Trial
open Law.File.Advance.Example (p contract debt)
def paper (o : Object) := {Law.File.Source.title p .delay contract with countervalue:=o}
def real (o) := status .business .text (paper o) p.incident p.asOf
def assumed (o k) := idea .business .text (paper o) p.incident p.asOf k
def value (o : Object) (k : Evidence) (a : Appraisal) :=
  compared .business .text (paper o) p.incident p.asOf k a 1
def comparedFine (o) (xs) := check .business .text (paper o) p.incident p.asOf 1 xs
def service : Appraisal := ⟨.service 4,1,1,7,.yes⟩
def cargo : Line := ⟨11,⟨.thing 9,1,1,4,.yes⟩⟩
def job : Line := ⟨12,⟨.work 5,1,1,3,.yes⟩⟩
def transport : Line := ⟨13,service⟩
theorem different :
    debt.object=.thing 9 ∧ Law.File.Source.issue p .agreement=some contract ∧
    real (.money 1)=.yes ∧ real (.thing 9)=.no ∧ real (.service 4)=.no ∧
    real (.work 5)=.no ∧ real (.right 8)=.no ∧
    assumed (.thing 9) .yes=some .yes ∧ assumed (.service 4) .yes=some .yes ∧
    assumed (.work 5) .yes=some .yes ∧ assumed (.other 8) .yes=some .yes ∧
    assumed (.money 1) .yes=none ∧ assumed (.service 4) .unknown=some .unknown := by
  repeat' first | apply And.intro | rfl
theorem theory :
    value (.service 4) .yes service=some 7 ∧
    value (.service 4) .no service=none ∧
    value (.service 4) .yes {service with evidence:=.conflict}=none ∧
    value (.service 4) .yes {service with coin:=2}=none ∧
    value (.work 4) .yes service=none ∧ comparedFine (.service 4) [transport]=none := by
  repeat' first | apply And.intro | rfl
theorem measureAll :
    comparedFine (.money 1) [cargo,job]=some ⟨7,0,0⟩ ∧
    comparedFine (.money 1) [transport]=some ⟨7,0,0⟩ ∧
    comparedFine (.money 1) [transport,job]=some ⟨7,3,0⟩ ∧
    comparedFine (.money 1) [cargo]=some ⟨4,0,3⟩ ∧
    comparedFine (.money 1) [cargo,{job with loss:=11}]=none ∧
    comparedFine (.money 1) [cargo,{job with price:={job.price with coin:=2}}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Value.Trial
