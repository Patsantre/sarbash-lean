import Dogma.SlotLocationsAnswer
import Dogma.SlotPartsTests

set_option autoImplicit false
set_option maxRecDepth 10000
namespace Dogma.Fulfilment.Slots.Parts.Places.Examples
open Parts.Tests (act cert second third shifted between job debt slot4 slot6 approvedNow)
def both : Quality.Order := ⟨debt job,third,[⟨.custom,8⟩,⟨.ordinary,9⟩]⟩
def itinerary : List Leg := [⟨slot4,some 8⟩,⟨slot6,some 9⟩]
def send (x y z : Nat) (u := second) : Positive :=
  ⟨both,true,true,[act job 11 ⟨2,0⟩ 1 (place:=x),act job 14 u 3 (place:=y),
    act job 12 third 6 (place:=z)]⟩
def trial (p : Positive) (v := Reading.quoted) (ds : List Reply := [])
    (t := third) (r := Standard.Reading.alternative) (legs := itinerary) :=
  answer v r p t both legs ds
def former (p : Positive) := Parts.answer .quoted .alternative p third (schedule both itinerary) []
def yes := some (Basis.proper (debt job))
def late := some (Basis.acceptedLate (debt job))

theorem repeat3620 :
    former (send 8 8 9)=yes ∧ former (send 9 9 8)=yes ∧ former (send 8 9 9)=yes ∧
    trial (send 8 8 9)=yes ∧ trial (send 9 9 8)=none ∧ trial (send 8 9 9)=none ∧
    trial (send 8 8 8)=none ∧ trial (send 8 8 9) (r:=.together)=none ∧
    trial (send 9 9 8) (legs:=[⟨slot4,some 9⟩,⟨slot6,some 8⟩])=yes := by
  repeat' first | apply And.intro | rfl

theorem splitLate :
    trial (send 8 8 9 shifted)=none ∧ trial (send 8 8 9 shifted) .accepted [approvedNow]=late ∧
    trial (send 8 9 9 shifted) .accepted [approvedNow]=none ∧
    trial (send 8 8 9 shifted) .accepted [approvedNow] between=none ∧
    trial (send 8 8 9 shifted) .accepted [cert between (id:=12)]=none ∧
    trial (send 8 8 9 shifted) .accepted [cert between (id:=14) (byWho:=5)]=none := by
  repeat' first | apply And.intro | rfl

theorem erased :
    let p := send 8 8 9
    let q := send 9 9 8
    (delivered p third).map paper = (delivered q third).map paper ∧
    ¬∃ f : List _ → Option Basis, f ((delivered p third).map paper) = trial p ∧
        f ((delivered q third).map paper) = trial q := by
  refine ⟨rfl,?_⟩
  rintro ⟨f,k,d⟩
  have a : yes = none := (show f ((delivered (send 8 8 9) third).map paper) = yes from k).symm.trans d
  contradiction

end Dogma.Fulfilment.Slots.Parts.Places.Examples
