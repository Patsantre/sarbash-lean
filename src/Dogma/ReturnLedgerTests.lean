import Dogma.ReturnLedger
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Ledger.Tests
open Trials

def day : Moment := ⟨10,2⟩
def cash (n : Nat) : Item Delivery := ⟨70,17,⟨9,1⟩,⟨7,10,20,.money 1,n⟩⟩
def trial (n : Nat) : CaseFile :=
  ⟨realty,tender realty,timeAt 2,contract false none,false,normal,n,[cash 40]⟩
def before := {normal with delivery:=some ⟨9,2⟩}
def heard := {normal with mailed:=[sentBack 2]}
def late := {normal with mailed:=[sentBack 3]}

theorem afterReturn :
    report (trial 20) ⟨10,1⟩=none ∧
    report (trial 20) day=some (.discharged ⟨8,5⟩,⟨20,40,40,0⟩) ∧
    report {trial 20 with letter:=heard} day=some (.objected,⟨0,40,60,0⟩) ∧
    report {trial 100 with letter:=heard,paid:=[]} day=some (.objected,⟨0,0,100,0⟩) ∧
    report (trial 100) day=some (.discharged ⟨8,5⟩,⟨100,0,0,40⟩) ∧
    report {trial 100 with letter:=late} ⟨10,3⟩=some (.discharged ⟨8,5⟩,⟨100,0,0,40⟩) ∧
    report {trial 100 with letter:=before} day=some (.discharged ⟨9,2⟩,⟨60,40,0,0⟩) := by
  repeat' first | apply And.intro | rfl

def tried (e : Item Delivery) := report {trial 20 with paid:=[e]} day
theorem separation :
    tried {cash 40 with uid:=8}=none ∧ tried {cash 40 with uid:=41}=none ∧
    tried {cash 40 with time:=⟨8,2⟩}=none ∧ tried {cash 40 with time:=⟨8,3⟩}=none ∧
    tried {cash 40 with time:=⟨8,4⟩}=none ∧ tried {cash 40 with time:=⟨8,5⟩}=none ∧
    tried {cash 40 with what:={(cash 40).what with recipient:=40}}=none ∧
    report {trial 20 with paid:=[cash 40,cash 40]} day=none ∧
    report {trial 20 with xs:=timeAt 4} day=none ∧
    report {trial 20 with letter:={normal with message:={normal.message with uid:=8}}} day=none ∧
    report {trial 20 with obstacle:=true} day=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Returned.Ledger.Tests
