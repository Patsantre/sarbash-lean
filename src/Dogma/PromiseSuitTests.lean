import Dogma.PromiseSuit
set_option autoImplicit false
namespace Dogma.Personal.Routes.Tape.Trial
open Promise
def file : File := {old with debt:=loan 7 100}
def cover : Cover := {Window.both with catalogue:=[file.debt]}
def opened : Moment := ⟨3,2⟩
def d (n : Nat) : Writ := ⟨1,0,7,1,n⟩
def p (n : Nat) : Writ := ⟨1,2,100,1,n⟩
def m (n : Nat) : Delivery := ⟨7,0,1,.money 1,n⟩
def g (n : Nat) : Delivery := ⟨100,2,1,.money 1,n⟩
def atN (i : Nat) (a : Action) : Item Action := ⟨i,11,⟨3,i⟩,a⟩
def test (es : List (Item Action)) (c:=cover) (t:=Moment.mk 3 12) (a:=opened) :=
  go c (Window.owed file) a t es

theorem remedies :
    test [atN 3 (.together (d 100) (p 100))]=some ⟨⟨100,100⟩,0,0⟩ ∧
    test [atN 3 (.askMain (d 100)),atN 4 (.askBail (p 100))]=some ⟨⟨100,100⟩,0,0⟩ ∧
    test [atN 3 (.askBail (p 100)),atN 4 (.askMain (d 100))]=some ⟨⟨100,100⟩,0,0⟩ ∧
    test [atN 3 (.askMain (d 37)),atN 4 (.askBail (p 63))]=some ⟨⟨100,100⟩,0,0⟩ ∧
    test [atN 3 (.together (d 100) (p 101))]=none ∧
    test [atN 3 (.together (d 100) (p 100))] {cover with spent:=1}=none ∧
    test [atN 3 (.together (d 100) (p 99))] {cover with spent:=1}=some ⟨⟨100,99⟩,0,0⟩ := by
  repeat' first | apply And.intro | rfl

def paid : List (Item Action) :=
  [atN 3 (.onMain (m 30)),atN 4 (.askBail (p 70)),atN 5 (.onBail (g 70)),atN 6 (.onMain (m 1))]
theorem receipts :
    test paid cover ⟨3,3⟩=some ⟨⟨70,100⟩,0,0⟩ ∧
    test paid cover ⟨3,5⟩=some ⟨⟨0,30⟩,0,0⟩ ∧
    test paid=some ⟨⟨0,30⟩,1,0⟩ ∧
    test [atN 3 (.onMain (m 30)),atN 4 (.askBail (p 71))]=none ∧
    test [atN 3 (.askBail (p 71)),atN 4 (.onMain (m 30))]=some ⟨⟨70,100⟩,0,0⟩ ∧
    test [atN 3 (.onMain (m 30)),atN 4 (.onBail (g 71))]=some ⟨⟨0,30⟩,0,1⟩ ∧
    test [atN 3 (.onBail (g 37)),atN 4 (.onMain (m 63)),atN 5 (.askMain (d 1))]=none ∧
    test [atN 3 (.onBail (g 37)),atN 4 (.onMain (m 63)),atN 5 (.askBail (p 1))]=none := by
  repeat' first | apply And.intro | rfl

theorem guards :
    test [atN 3 (.onBail {g 70 with forKey:=7})]=none ∧
    test [atN 3 (.onBail {g 70 with giver:=0})]=none ∧
    test [atN 3 (.onMain {m 70 with recipient:=2})]=none ∧
    test [atN 3 (.together (d 100) {p 100 with currency:=2})]=none ∧
    test [atN 3 (.askBail (d 100))]=none ∧
    test [{atN 3 (.onBail (g 70)) with deal:=12}]=none ∧
    test [atN 3 (.onMain (m 10)),{atN 4 (.onMain (m 10)) with uid:=3}]=none ∧
    test [atN 3 (.onMain (m 10)),{atN 3 (.onBail (g 10)) with uid:=4}]=none ∧
    test [atN 3 (.askMain (d 100))] cover ⟨3,4⟩ ⟨3,1⟩=none ∧
    test [atN 2 (.askMain (d 100))]=none ∧
    test [] {cover with guaranty:={bank with id:=7}}=none ∧
    test [] {cover with guaranty:={bank with route:=.subsidiary}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Tape.Trial
