import Dogma.ExpensePoint
set_option autoImplicit false
namespace Dogma.Costs.Point.Tests
def road : Expense := ⟨sale,.transport,12⟩
def deal : Direction := ⟨sale,.transport,⟨.contract,20⟩⟩
def practice : Direction := ⟨sale,.transport,⟨.practice,20⟩⟩
def must : Direction := ⟨sale,.transport,⟨.act,10⟩⟩
def other : Direction := {deal with debt:={sale with source:=818}}

theorem versions :
    options road none=none ∧ options road (some [])=some [] ∧
    options road (some [[]])=some [⟨10,12,[]⟩] ∧
    options road (some [[deal],[]])=some [⟨20,12,[deal.charge]⟩,⟨10,12,[]⟩] ∧
    options road (some [[deal,must]])=some [] ∧
    options road (some [[deal,practice]])=some [⟨20,12,[deal.charge,practice.charge]⟩] ∧
    options road (some [[other]])=some [⟨10,12,[]⟩] ∧
    options {road with kind:=.material} (some [[deal]])=some [⟨10,12,[]⟩] := by decide

def expense (gain : Nat) :=
  (single road [],decide (road.sum≤gain))

theorem reliance :
    expense 12=([⟨10,12,[]⟩],true) ∧ expense 11=([⟨10,12,[]⟩],false) := by decide
end Dogma.Costs.Point.Tests
