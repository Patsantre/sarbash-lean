import Dogma.SuretyOrder
import Dogma.SuretyCalendarTests
set_option autoImplicit false
namespace Dogma.Personal.Period.Year.Ordered.Probe
open Days Year.Test
def regular : Precise := ⟨exampleCase,2,2,2⟩
def late : Precise := ⟨pastDue,2,2,2⟩
def petition (d p : Nat) : Entry := ⟨Year.Test.suit d,p⟩
def run (a : Precise) (d p : Nat) (strict := true) (early := false) (mode := Start.due) :=
  effective (cal false) mode early strict a [petition d p] (jan.serial+500)
theorem sameDate :
    run regular 59 1=false ∧ run regular 59 2=false ∧ run regular 59 3=true ∧
    run regular 59 1 false=false ∧ run regular 59 2 false=true ∧
    run regular 59 1≠trial exampleCase [Year.Test.suit 59] ∧
    run regular 424 200=true ∧ run regular 425 0=false ∧
    run late 59 1=false ∧ run late 59 2=true ∧ run late 59 3=true ∧
    run late 400 1=false ∧ run late 400 1 true false .laterSigning=true := by
  repeat' first | apply And.intro | rfl | decide

theorem calls :
    run regular 39 3=false ∧ run regular 39 1 true true=false ∧
    run regular 39 2 true true=false ∧ run regular 39 3 true true=true ∧
    run regular 39 2 false true=true ∧ run regular 425 1 false true=false ∧
    run {regular with base:={exampleCase with acceleration:=some feb.serial},callPos:=1}
      59 2 true true=true ∧
    run {regular with base:={exampleCase with acceleration:=some feb.serial},callPos:=4}
      59 2 true true=false ∧
    run {regular with base:={exampleCase with acceleration:=none},callPos:=1}
      59 2 true true=false := by
  repeat' first | apply And.intro | rfl

def reaches (x : Act) (t := 500) := counts (cal false) .due false true regular
  (jan.serial+t) ⟨x,3⟩
theorem typeAndTime :
    reaches {Year.Test.suit 59 with kind:=.letter}=false ∧
    reaches {Year.Test.suit 59 with by_:=7}=false ∧ reaches {Year.Test.suit 59 with against:=7}=false ∧
    reaches {Year.Test.suit 59 with security:=2}=false ∧ reaches {Year.Test.suit 59 with main:=12}=false ∧
    reaches (Year.Test.suit 60) 59=false ∧ reaches (Year.Test.suit 59) 59=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Period.Year.Ordered.Probe
