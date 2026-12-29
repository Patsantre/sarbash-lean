import Dogma.LossPairConservation
import Dogma.EconomicExamples



set_option autoImplicit false
namespace Dogma.Injury.Restitution.Batch.Tests
open Redress.Fault.Trials (day file yes)

def hit (i : Key) : Impact :=
  ⟨file true yes yes 6,⟨i,4,7,3,2,day 4,true,8,12⟩,day 5⟩
def way (i : Key) : Route :=
  ⟨⟨91,4,7,.statute,2,3,.doAct,.money 8,12⟩,.restore (episode (hit i)),false,false,false⟩
def pay (i k n : Nat) : Wire := ⟨i,4,⟨7,i⟩,⟨k,2,3,.money 8,n⟩⟩
def five := pay 1 91 5
def book (i : Key) (rs : List Route) (xs := [five]) : File := ⟨hit i,day 8,day 9,rs,xs⟩
def debit (i : Key) := book i [way i]
def idle (i : Key) := book i []
def run := inspect .explanation

theorem individual :
    review .explanation (debit 42) = some ⟨5,7,0⟩ ∧
    review .explanation (debit 43) = some ⟨5,7,0⟩ ∧
    run (debit 42) (debit 43) = none ∧
    run (idle 42) (idle 43) = none ∧
    run (debit 42) (idle 43) = some (⟨5,7,0⟩,⟨0,12,0⟩) ∧
    run (idle 42) (debit 43) = some (⟨0,12,0⟩,⟨5,7,0⟩) ∧
    run (debit 42) (idle 42) = none ∧
    run (debit 42) (book 43 [] []) = none := by
  repeat' first | apply And.intro | rfl

def aside (a : Evidence) :=
  book 42 [{way 42 with reason := .independent 7 a}]

theorem outside :
    run (aside .yes) (idle 43) = some (⟨0,12,0⟩,⟨0,12,0⟩) ∧
    run (aside .unknown) (idle 43) = none ∧
    run (aside .no) (idle 43) = none ∧
    run (aside .yes) (debit 43) = none ∧
    run (book 42 [{way 42 with reason := .unidentified}]) (idle 43) = none ∧
    run (book 42 [way 42] [five,five]) (book 43 [] [five,five]) = none := by
  repeat' first | apply And.intro | rfl

def both (n : Nat) (m : Nat) :=
  let xs := [five,pay 2 42 n,pay 3 43 m]
  run (book 42 [way 42] xs) (book 43 [] xs)

theorem excess :
    both 7 12 = some (⟨12,0,0⟩,⟨12,0,0⟩) ∧
    both 8 11 = some (⟨12,0,1⟩,⟨11,1,0⟩) ∧
    both 8 12 = some (⟨12,0,1⟩,⟨12,0,0⟩) ∧
    run (book 42 [way 42] [five,{pay 2 43 5 with uid := 1}])
      (book 43 [] [five,{pay 2 43 5 with uid := 1}]) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Restitution.Batch.Tests
