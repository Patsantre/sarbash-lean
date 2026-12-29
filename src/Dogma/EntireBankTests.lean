import Dogma.EntireBank
import Dogma.ChoicePlaceTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Selection.Tests
open Path.Tests (path crash time back)

def second := {a with clientAccount:=121}
def otherParty := {second with chosenBy:=10}
def assess (k : Bool) (x : Service) :=
  let c := via [a,x]
  (institution k .choice c a,value k {path with c:=c} time (some crash) (some (back 37)))

theorem institutionWide :
    assess true second=(some 20,some (20,63)) ∧
    assess false second=(none,none) ∧
    allocate .choice (via [a,otherParty]) a=some 20 ∧
    assess true otherParty=(none,none) ∧
    assess true {otherParty with institution:=200}=(some 20,some (20,63)) ∧
    assess true {otherParty with client:=21}=(some 20,some (20,63)) ∧
    institution true .choice elsewhere a=some 20 ∧
    institution true .confirmedPlace elsewhere a=none ∧
    institution true .choice (via [otherParty,a]) a=none ∧
    institution true .choice (via [a,{otherParty with chosenBy:=11}]) a=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Bank.Selection.Tests
