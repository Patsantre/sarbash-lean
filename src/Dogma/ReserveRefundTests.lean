import Dogma.ReserveRefundProof
import Dogma.ReservePositionTests
set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Dogma.Reserve.Refunds.Example
open Position.Trial (installment later)
open Reserve.Tests (closeTime rental)
def first : Moment := ⟨4,1⟩
def second : Moment := ⟨4,2⟩
def endOf : Moment := ⟨5,0⟩
def setup (n : Nat) : Case := ⟨.automatic,.independent,installment n,none,.none⟩
def future := setup 1
def expired := {future with discharge:=closeTime}
def noneLeft := setup 0
def clean := {future with file:=rental 1 2 6}
def transferred (i : Nat) (t : Moment) (n : Nat) : Item Receipt :=
  ⟨i,1,t,⟨4,3,2,.money 1,n,true⟩⟩
def pay1 := transferred 5 first 1
def pay2 := transferred 6 second 1
def due : Account := ⟨8,0,0,2,true⟩
def held : Account := ⟨8,0,2,0,false⟩

theorem installmentTest :
    decideOn noneLeft [] first=some ⟨due,3,2,0,2⟩ ∧
    decideOn future [] first=some ⟨held,3,2,0,0⟩ ∧
    decideOn expired [] ⟨3,9⟩=some ⟨held,3,2,0,0⟩ ∧
    decideOn expired [] ⟨4,0⟩=some ⟨due,3,2,0,2⟩ ∧
    decideOn {expired with redirect:=later} [pay1] first=some ⟨⟨8,1,0,1,true⟩,3,2,1,0⟩ ∧
    decideOn {expired with redirect:=.unknown} [] first=none ∧
    decideOn clean [] ⟨3,9⟩=some ⟨⟨0,0,10,0,false⟩,3,2,0,0⟩ ∧
    decideOn clean [] ⟨3,10⟩=some ⟨⟨0,0,0,10,true⟩,3,2,0,10⟩ := by
  repeat' first | apply And.intro | rfl

theorem crossed :
    decideOn future [pay1] first=none ∧
    decideOn expired [transferred 3 ⟨3,9⟩ 1] endOf=none ∧
    decideOn expired [pay1,pay2] ⟨4,0⟩=some ⟨due,3,2,0,2⟩ ∧
    decideOn expired [pay1,pay2] first=some ⟨due,3,2,1,1⟩ ∧
    decideOn expired [pay1,pay2] second=some ⟨due,3,2,2,0⟩ ∧
    decideOn expired [pay1,{pay2 with uid:=5}] endOf=none ∧
    decideOn expired [pay1,{pay2 with time:=first}] endOf=none ∧
    decideOn expired [pay2,pay1] endOf=none ∧
    decideOn expired [pay1,transferred 6 second 2] endOf=none := by
  repeat' first | apply And.intro | rfl

def inspect (r : Receipt) := decideOn expired [pay1,{pay2 with what:=r}] endOf
theorem onAccount :
    inspect {pay2.what with sender:=1}=some ⟨due,3,2,1,1⟩ ∧
    inspect {pay2.what with debt:=5}=some ⟨due,3,2,1,1⟩ ∧
    inspect {pay2.what with recipient:=4}=some ⟨due,3,2,1,1⟩ ∧
    inspect {pay2.what with asset:=.money 2}=some ⟨due,3,2,1,1⟩ ∧
    inspect {pay2.what with received:=false}=some ⟨due,3,2,1,1⟩ ∧
    inspect pay2.what=some ⟨due,3,2,2,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.Refunds.Example
