import Dogma.DefenceDelivery
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Plural.Defence.Delivery.Tests
open Defence.Trials (missing)
open Pleading.Tests (writ)

def closedAt : Moment := ⟨4,3⟩
def ask (p : Person) (a : Exchange.Case) (complete := closedAt) :=
  let s := writ house p
  both s ⟨54,17,closedAt,⟨s,p⟩⟩ a complete ⟨4,4⟩

def move (n : Nat) (p := 11) (i := 2) : Item Dogma.Delivery :=
  ⟨71,17,⟨4,i⟩,⟨7,p,20,.money 1,n⟩⟩
def arrived (n := 100) (p := 10) (i := 2) : Item Dogma.Delivery :=
  ⟨72,17,⟨4,i⟩,⟨8,20,p,.thing 7,n⟩⟩
def test (es : List (Item Dogma.Delivery)) (p := 11) :=
  ask p {missing 10 with xs:=es}
def suspend : At := ⟨100,true,true⟩
def noTotalAbsence : At := ⟨100,false,false⟩

theorem bothMay :
    test []=some (suspend,suspend) ∧ test [] 10=test [] ∧
    test [move 40]=some (suspend,⟨60,true,false⟩) ∧ test [move 40] 10=test [move 40] ∧
    test [move 40 10 0]=some (⟨60,true,false⟩,⟨60,true,false⟩) ∧
    test [move 100]=some (suspend,⟨0,false,false⟩) ∧
    test [move 40 15]=test [] ∧ test [{move 40 with what:={ (move 40).what with recipient:=10}}]=test [] ∧
    test [arrived]=some (suspend,noTotalAbsence) ∧
    test [arrived 10]=some (suspend,noTotalAbsence) ∧ test [arrived 100 11]=test [] ∧
    test [arrived 100 10 0]=some (noTotalAbsence,noTotalAbsence) := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    ask 11 (missing 10 true)=none ∧
    ask 11 (missing 10 false true)=some (⟨100,true,false⟩,⟨100,true,false⟩) ∧
    ask 11 {missing 10 with due:=⟨4,1⟩}=some (noTotalAbsence,suspend) ∧
    ask 11 (missing 10) ⟨4,2⟩=none ∧ ask 11 (missing 10) ⟨4,5⟩=none ∧
    ask 11 (missing 30)=none ∧ ask 12 (missing 10)=none ∧
    test [move 40 11 1]=none ∧ test [arrived 100 10 3]=none ∧
    test [move 40,arrived]=none ∧ test [{move 40 with uid:=53}]=none ∧
    test [move 40 11 0,arrived]=some (⟨60,true,false⟩,⟨60,false,false⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Defence.Delivery.Tests
