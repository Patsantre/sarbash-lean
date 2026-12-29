import Dogma.Workers
set_option autoImplicit false
namespace Dogma.Third.Worker.Tests

def term : Policy := ⟨coverage,30,true,true,employee .agreement .right⟩
def file (x : Policy) : Papers :=
  ⟨x,[x],[⟨20,2⟩,⟨10,2⟩],⟨10,30,⟨1,1⟩,⟨3,1⟩⟩⟩
def f := file term
def changed := {term with condition:={term.condition with what:=⟨.agreement,31,.right⟩}}
def now : Moment := ⟨2,1⟩

theorem worker :
    illustration f now 30=true ∧
    illustration f ⟨2,0⟩ 30=false ∧
    illustration f ⟨3,2⟩ 30=true ∧
    illustration {f with job:={f.job with untilAt:=now}} now 30=false ∧
    illustration (file {term with life:=false}) now 30=false ∧
    illustration (file changed) now 30=false ∧
    common430 coverage changed.condition now 31 20=true ∧
    illustration (file changed) now 31=false ∧
    illustration {f with archive:=[changed]} now 30=false ∧
    illustration {f with votes:=[⟨20,2⟩,⟨30,2⟩,⟨10,2⟩]} now 30=false ∧
    illustration {f with votes:=[⟨20,2⟩,⟨10,3⟩]} now 30=false := by decide

theorem common :
    common430 coverage term.condition now 30 20=true ∧
    common430 {coverage with kind:=84} term.condition now 30 20=true ∧
    common430 coverage term.condition now 30 10=false ∧
    common430 {coverage with key:=8} term.condition now 30 20=false ∧
    common430 coverage (employee .statute .right) now 30 20=false ∧
    towards coverage [employee .statute .right] 30 20=true := by decide

end Dogma.Third.Worker.Tests
