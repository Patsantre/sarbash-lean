import Dogma.ReserveIncome
import Dogma.ReserveRefundTests
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Reserve.Income.Tests
open Refunds.Example (noneLeft clean endOf pay1 pay2 first future)
def plain : Inquiry := ⟨noneLeft,1,.silent,3,true,false,false⟩
def showAt (x : Inquiry) (xs : Refunds.History) (v := Rationale.negotiated) (t := endOf) :=
  (answer x xs t v).map fun a => (a.title,a.charge,a.fund.remaining,a.lateBasis)

theorem defaultCase :
    showAt plain []=some (.exceptDeposit,some 0,2,true) ∧
    showAt plain [] .paidUse=some (.exceptDeposit,some 6,2,true) ∧
    showAt plain [] .broadExclusion=some (.exceptDeposit,some 0,2,false) ∧
    showAt {plain with contract:=.unknown} []=some (.insufficient,none,2,true) ∧
    showAt {plain with contract:=.includeFee} []=some (.specialContract,some 6,2,true) ∧
    showAt {plain with account:=future} []=some (.exceptDeposit,some 0,0,false) ∧
    showAt {plain with currency:=2} []=none ∧
    showAt plain [pay1,pay2] .negotiated first=some (.exceptDeposit,some 0,1,true) ∧
    showAt plain [pay1,pay2]=some (.exceptDeposit,some 0,0,false) ∧
    showAt {plain with penalty:=true} [pay1]=some (.exceptDeposit,some 0,1,false) ∧
    showAt {plain with penalty:=true,excepted:=true} [pay1]=some (.exceptDeposit,some 0,1,true) := by
  repeat' first | apply And.intro | rfl

def horizon (e : Key) : Inquiry :=
  let y := clean.file
  let z := {y with trigger:={y.trigger with event:=e},pact:={y.pact with untilDay:=⟨6,1⟩}}
  {plain with account:={clean with file:=z},contract:=.includeFee,overdue:=false}

theorem earlierOf :
    showAt (horizon 5) [] .negotiated ⟨8,1⟩=some (.specialContract,some 6,2,false) ∧
    showAt (horizon 6) [] .negotiated ⟨8,1⟩=some (.specialContract,some 15,10,false) ∧
    showAt (horizon 6) [] .negotiated ⟨2,1⟩=some (.specialContract,some 3,0,false) ∧
    showAt (horizon 5) [] .negotiated ⟨2,1⟩=some (.specialContract,some 3,0,false) ∧
    showAt (horizon 5) [] .negotiated ⟨0,1⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.Income.Tests
