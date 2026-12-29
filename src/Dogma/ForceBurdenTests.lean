import Dogma.ForceBurden
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Redress.Fault.Proof.Tests
open Trials

def merchant := file true yes yes 6
def trace (a : File) (n : Nat) :=
  let t := day n
  (decideAt a n,subject .business a t .force,subject .business a t .noFault,
    riskBearer .business .text a t,(charged a n).map Bond.units)
def person := some (breach.debt.debtor,day 4)
def report (n : Nat) : Event :=
  let r : Finding := ⟨day n,.yes⟩
  ⟨7,4,.external,day 3,some (day 6),r,r,r,r⟩

theorem cause :
    trace merchant 3=(.inconsistent,none,none,none,none) ∧
    trace merchant 5=(.pending,person,none,none,none) ∧
    trace merchant 6=(.risk,person,none,person,some 90) ∧
    trace (file false yes yes 6) 6=(.diligent,person,person,none,none) ∧
    trace (kept (day 3) .gross) 6=(.culpable,person,none,none,some 90) ∧
    trace (withFire true (report 4)) 6=(.force,person,none,none,none) ∧
    trace (withFire true (report 7)) 7=(.risk,person,none,person,some 90) ∧
    trace (withFire true {report 4 with cause:=.supplier}) 6=(.risk,person,none,person,some 90) ∧
    trace (withFire true {report 4 with unavoidable:=no}) 6=(.risk,person,none,person,some 90) := by
  repeat' first | apply And.intro | rfl

def readAt (r : TimeOfFinding) (xs : List Event) :=
  review r .business .text {merchant with events:=xs} (day 6)

theorem chronology :
    let e := report 4
    let n := {e with extraordinary:=no}
    readAt .state [report 1]=.inconsistent ∧
    readAt .state [report 3]=.force ∧ readAt .afterBreach [report 3]=.inconsistent ∧
    readAt .afterBreach [e]=.force ∧ readAt .state [e]=.force ∧
    readAt .state [n]=.risk ∧ readAt .state [e,n]=.inconsistent ∧
    readAt .state [n,e]=.inconsistent ∧
    readAt .state [e,{n with stop:=none}]=.inconsistent ∧
    readAt .state [e,{n with start:=day 2}]=.force ∧
    readAt .state [e,{n with obligation:=4}]=.force ∧
    readAt .state [{e with extraordinary:=⟨day 4,.conflict⟩}]=.inconsistent ∧
    readAt .state [{e with makesImpossible:=no}]=.risk := by
  intro e n; repeat' first | apply And.intro | rfl
theorem silent :
    let cash := {report 4 with cause:=.funds,extraordinary:=⟨day 5,.conflict⟩}
    let later := {report 7 with extraordinary:=⟨day 7,.no⟩}
    readAt .state [cash]=.risk ∧ readAt .state [report 4,cash]=.force ∧
    readAt .state [cash,report 4]=.force ∧ readAt .afterBreach [cash,report 4]=.force ∧
    readAt .state [report 7,later]=.risk ∧ readAt .state [report 4,later]=.force ∧
    readAt .state [later,report 4]=.force ∧
    decideAt {merchant with events:=[report 7,later]} 8=.risk ∧
    decideAt {merchant with close:=some (day 8),events:=[report 7,later]} 8=.inconsistent ∧
    readAt .state [report 4,{report 7 with makesImpossible:=no}]=.inconsistent := by
  intro cash later
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Proof.Tests
