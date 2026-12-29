import Dogma.ChoicePlace
import Dogma.SelectedFailureTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Selection.Tests
open Path.Tests (path crash time back)

def atOffice := via [a] (some 33)
def elsewhere := via [a] (some 45)
def mixed := via [a,{a with chosenBy:=10}]
def sender := {a with chosenBy:=10}

theorem separate :
    place atOffice=[33] ∧ place elsewhere=[45] ∧
    allocate .choice atOffice a=some 20 ∧ allocate .choice elsewhere a=some 20 ∧
    allocate .confirmedPlace atOffice a=some 20 ∧ allocate .confirmedPlace elsewhere a=none ∧
    allocate .choice (via [sender] (some 45)) sender=none ∧
    allocate .choice mixed a=none ∧ allocate .confirmedPlace mixed a=none ∧
    allocate .choice (via [sender,a]) a=none ∧
    allocate .choice (via [a,{b with clientAccount:=120,chosenBy:=10}]) a=some 20 ∧
    allocate .choice (via [a,{a with client:=21}]) a=none ∧
    allocate .choice {elsewhere with claim:={h.claim with conduct:=.abstain}} a=none := by
  repeat' first | apply And.intro | rfl

theorem loss :
    frozen {path with c:=atOffice} time (some crash) (some (back 37))=some (20,63) ∧
    frozen {path with c:=mixed} time (some crash) (some (back 37))=none ∧
    frozen {path with c:=elsewhere} time (some crash) (some (back 37))=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Bank.Selection.Tests
