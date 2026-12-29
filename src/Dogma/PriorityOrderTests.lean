import Dogma.PriorityOrder
set_option autoImplicit false
namespace Dogma.Destination.Order.Tests
def protectedDebt := {firstDebt with secured:=true}
def three := [protectedDebt,secondDebt,later]
def group := [protectedDebt,secondDebt,{later with due:=some 8}]
def sequence (n : Nat) (es := three) (s := Signal.absent) :=
  amounts (report extended (paid n) es s usual)

theorem priority :
    sequence 80=(0,80,0,0,none) ∧
    sequence 100=(0,100,0,0,none) ∧
    sequence 110=(0,100,10,0,none) ∧
    sequence 110 three.reverse=sequence 110 ∧
    sequence 240=(40,100,100,0,none) ∧
    sequence 110 group=(0,55,55,0,none) ∧
    sequence 240 group=(40,100,100,0,none) ∧
    sequence 80 three (named 7)=(80,0,0,0,none) ∧
    sequence 80 three .unknown=(0,0,0,80,some .missingDirection) ∧
    amounts (best group {} usual 110)=(0,0,0,110,some .partialTie) ∧
    amounts (best three extended ⟨⟨.yes,.no⟩,plain⟩ 240)=(0,0,0,240,some .law) ∧
    amounts (best three {extended with path:=.timeOnly} usual 110)=(100,10,0,0,none) := by
  repeat' first | apply And.intro | rfl

def equalGrade := [firstDebt,secondDebt,later]
def notYet := [debt 7 100 1 (some 55),debt 8 100 2 (some 54),debt 9 100 3 (some 51)]
def noDates := [debt 7 100 3 none,debt 8 100 2 none,debt 9 100 1 none]

theorem senior :
    sequence 120 equalGrade=(100,20,0,0,none) ∧
    sequence 230 equalGrade=(100,100,30,0,none) ∧
    sequence 120 notYet=(0,20,100,0,none) ∧
    sequence 230 notYet=(30,100,100,0,none) ∧
    sequence 230 noDates=(30,100,100,0,none) ∧
    sequence 230 noDates.reverse=sequence 230 noDates ∧
    sequence 230 unlike=(0,0,0,230,some .accounts) ∧
    sequence 120 unlike=(0,0,0,120,some .differentClocks) := by
  repeat' first | apply And.intro | rfl

end Dogma.Destination.Order.Tests
