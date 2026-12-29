import Dogma.CessionPriorNotice
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Mail.Trials
open Cession.Trials
def back6 := {v with next:=6}
def toNine : Move := ⟨14,17,7,2,6,9,⟨8,1⟩⟩
def toTen : Move := ⟨15,17,7,2,9,10,⟨9,1⟩⟩
def again (xs : List Letter) (who := 6) :=
  runAt (inbox xs) [changeOf m,changeOf u,changeOf back6,changeOf toNine,changeOf toTen,
    payAt 30 who 61 10 4]
def initial := letter m 3 5 2
def repeated (pos : Nat) := letter back6 7 10 pos
def middle := letter u 6 10 4

theorem samePayee :
    again [initial,repeated 3]=some (10,6,39,0,61,0) ∧
    again [initial,repeated 4]=again [initial,repeated 3] ∧
    again [initial,repeated 5]=again [initial,repeated 3] ∧
    again [repeated 4,initial]=again [initial,repeated 3] ∧
    again [y,repeated 4]=none ∧
    again [y,repeated 4] 9=some (10,6,100,0,0,61) ∧
    again [y,repeated 4] 10=some (10,6,39,61,0,0) ∧
    again [initial,middle,repeated 4]=none ∧
    again [initial,repeated 4,middle]=none ∧
    again [initial,middle,repeated 4] 9=some (10,6,100,0,0,61) ∧
    again [initial,middle,repeated 4] 7=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Trials
