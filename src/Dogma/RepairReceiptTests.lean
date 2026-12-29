import Dogma.RepairReceipt
import Dogma.RepairOrderTests
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Receipt.Tests
open Repair.Tests (hire c g norm time provided)

def other := {provided with what:={provided.what with giver:=4}}
def onCall : Actor.Employment := ⟨4,2,7,4,true,⟨2,0⟩,some ⟨5,1⟩⟩
def order : Item Actor.Order := ⟨11,4,⟨4,1⟩,⟨2,4,3,7,55,70,true,false⟩⟩
def contractor : Foreign.Tender :=
  {frame:={principal:=c.q.debt,proposal:=other,directions:=[order]},due:=c.q.due}
def employee : Foreign.Tender :=
  {frame:={principal:=c.q.debt,proposal:=other,jobs:=[onCall]},due:=c.q.due}

def answer (q : Foreign.Tender) (b := true) :=
  consider norm (append c q b) hire g (time 2)
def entry (e : Item Delivery) := consider norm {c with history:=[e]} hire g (time 2)
theorem acceptance :
    contractor.frame.assigned=true ∧ Foreign.must .listed contractor=true ∧
    Foreign.taken contractor true=true ∧ (Foreign.residual contractor true).openAmount=0 ∧
    delivered contractor true=true ∧ answer contractor=false ∧
    answer contractor false=true ∧
    answer {contractor with selectPerson:=[.essence]}=false ∧
    Foreign.must .listed {contractor with selectPerson:=[.essence]}=false ∧
    Actor.actor [onCall] c.q.debt other=2 ∧ Foreign.taken employee true=false ∧
    delivered employee true=true ∧ answer employee=false ∧ answer employee false=true ∧
    entry other=false ∧ entry {other with time:=time 3}=true ∧
    entry {other with what:={other.what with object:=.work 2}}=true ∧
    entry {other with what:={other.what with recipient:=9}}=true ∧
    entry {other with what:={other.what with units:=2}}=false ∧
    answer {employee with frame:={employee.frame with proposal:={other with what:={other.what with units:=2}}}}=false := by
  repeat' first | apply And.intro | rfl

def more :=
  let d := {c.q.debt with units:=2}
  let x := {c with q:={c.q with debt:=d},history:=[other]}
  consider norm x {hire with quantity:=2} {g with quantity:=2} (time 2)

theorem partialWork : more=false := by rfl

end Dogma.Redress.Replacement.Repair.Receipt.Tests
