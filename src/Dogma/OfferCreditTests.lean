import Dogma.OfferCredit
import Dogma.OfferGroundsTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Dogma.OfferScale.MeasuredLot.Credit.Tests
open Trial Cases
def before := {item 8 with paid:=[previous 2]}
def intact := {free with together:=true}
def indivisible := {free with separable:=false}
def absent : Help := ⟨[],true,true⟩
def allTen := {direct with paid:=[previous 2]}

theorem oldGap :
    Instalments.actual (intact.forDebt debt) ⟨previous 2,6,true⟩ ⟨5,1⟩ = settle 10 0 ∧
    checked before intact = some (.yes,8) ∧ either before intact absent = some .yes ∧
    refusal before intact = some (.no,10) ∧ decideCase before intact absent = some .no ∧
    refusal before indivisible = some (.no,10) ∧
    refusal before free = some (.yes,8) ∧ refusal allTen intact = some (.yes,10) ∧
    refusal allTen free = some (.no,8) := by
  repeat' first | apply And.intro | rfl

theorem otherReason :
    decideCase before intact (office .terms) = some .yes ∧
    decideCase before intact {office .terms with noOtherWay:=false} = some .no ∧
    decideCase before intact (office .act) = some .no ∧
    decideCase before free absent = some .yes ∧
    refusal (item 7) must = some (.no,10) ∧
    refusal (item 8) must = some (.yes,10) ∧
    refusal good must = some (.yes,10) := by
  repeat' first | apply And.intro | rfl

def collision := {before with paid:=[{previous 2 with uid:=33}]}
def splitTwo := {before with paid:=[{previous 1 with uid:=30,time:=⟨4,0⟩},previous 1]}
theorem strict :
    view collision intact = view before intact ∧ refusal collision intact = none ∧
    decideCase collision intact (office .terms) = none ∧
    refusal splitTwo intact = some (.no,10) ∧ refusal splitTwo free = some (.yes,8) ∧
    refusal {before with paid:=[{previous 2 with time:=⟨5,1⟩}]} intact = none ∧
    refusal {before with paid:=[{previous 2 with what:={(previous 2).what with recipient:=4}}]} intact = none ∧
    refusal {before with paid:=[previous 11]} intact = none := by
  repeat' first | apply And.intro | rfl
end Dogma.OfferScale.MeasuredLot.Credit.Tests
