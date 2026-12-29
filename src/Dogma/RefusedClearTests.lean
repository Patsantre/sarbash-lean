import Dogma.RefusedClear
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Deposit.Price.Tests
open Dogma.Deposit.Trials
def bySeller := [right money,here money,disburse money .seller]
def endAt (v : Moment) := {r with ends:=some v}
def late := endAt ⟨9,1⟩
def early := endAt ⟨6,1⟩
def aligned := endAt ⟨7,1⟩
def byBuyer := [sent money,demandAt money,disburse money .buyer]
def twice := [right money,act money 18 7 2 .clear,here money,disburse money .seller]

theorem earlyPayment :
    Directions.available (file late d) d bySeller ⟨7,1⟩ .seller=true ∧
    hear late (some d) bySeller ⟨6,1⟩=some (.lodged .held) ∧
    possible late d bySeller ⟨6,1⟩ .buyer=true ∧
    possible late d bySeller ⟨7,1⟩ .seller=false ∧
    hear late (some d) bySeller ⟨8,3⟩=none ∧
    left early (some d) bySeller ⟨8,3⟩=none ∧
    left r (some d) twice ⟨8,3⟩=none ∧
    left late (some d) byBuyer ⟨8,3⟩=some 100 := by
  repeat' first | apply And.intro | rfl

theorem rightTime :
    possible aligned d bySeller ⟨7,0⟩ .seller=false ∧
    possible aligned d bySeller ⟨7,1⟩ .seller=true ∧
    possible r d bySeller ⟨7,1⟩ .seller=true ∧
    hear aligned (some d) bySeller ⟨8,2⟩=some (.lodged .held) ∧
    hear aligned (some d) bySeller ⟨8,3⟩=some (.lodged (.out .seller)) ∧
    possible aligned d bySeller ⟨8,3⟩ .buyer=false ∧
    left aligned (some d) bySeller ⟨8,3⟩=some 0 ∧
    left aligned (some d) [] one=some 0 ∧
    possible aligned d [] one .seller=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Price.Tests
