import Dogma.OpenReward
set_option autoImplicit false
namespace Dogma.Rescue.OpenReward.Tests
open Origin Specific

def bonus (p : Person) : Bond := ⟨1,7,1,.unilateral,20,p,.doAct,.money 1,30⟩
def next (t : Moment) := {common 10 with cutoff:=t}
def paid := unit 4 1 10 ⟨4,1⟩
def wrongTime := {common 10 with discovered:=some ⟨10,2,⟨1,1⟩⟩}

theorem phases :
    status (next ⟨1,0⟩)=.unconfirmed ∧ status (next ⟨1,1⟩)=.bound 20 2 30 ∧
    status (next ⟨3,0⟩)=.bound 20 2 30 ∧ status (next ⟨3,1⟩)=.due (bonus 10) ∧
    status wrongTime=.bound 20 2 30 ∧ status (common 11)=.due (bonus 11) ∧
    status {common 10 with discovered:=some ⟨10,3,⟨3,1⟩⟩}=.bound 20 2 30 := by decide

def q : Scope := ⟨30,none,.create (bonus 10)⟩

theorem authority :
    perform [] ⟨20,none,.create (bonus 10)⟩ = some (.established (bonus 10)) ∧
    perform [] q = none ∧
    perform [⟨.contract,q⟩] q = some (.established (bonus 10)) ∧
    perform [⟨.statute,q⟩] q = some (.established (bonus 10)) ∧
    perform [⟨.contract,{q with change:=.create (bonus 11)}⟩] q = none := by decide

theorem earned :
    combined (next ⟨3,1⟩) [paid]=some (30,none) ∧
    combined (next ⟨4,1⟩) [paid]=some (22,none) ∧
    combined (next ⟨6,1⟩) [paid]=some (22,some 8) ∧
    combined (common 10) [paid,sample]=some (22,some 0) ∧
    combined (common 10) [sample]=some (30,some 0) ∧
    combined (common 10) [unit 4 1 11 ⟨4,1⟩]=some (30,some 8) ∧
    combined (common 10) [unit 4 2 10 ⟨4,1⟩]=some (30,some 8) ∧
    combined ambiguous [paid]=none ∧ combined (common 10) [paid,paid]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Rescue.OpenReward.Tests
