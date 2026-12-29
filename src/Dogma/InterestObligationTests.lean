import Dogma.InterestObligation
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000
namespace Dogma.Overdue.Compound.Pair.Tests
open Compound.Trials (both law personal pending)
def debt := {Overdue.Trials.debt with units:=100}
def file : File := ⟨debt,3,debt,both,⟨3,0⟩,⟨3,6⟩,⟨4,0⟩,⟨4,6⟩,true,[],.no⟩
def remit (n : Nat) : Item Delivery := ⟨40,1,⟨3,6⟩,⟨3,4,5,.money 9,n⟩⟩
def actual (e : Item Delivery) := {file with payments:=[e]}
def totals (f : File) :=
  (forecast f 1000 1000).map fun z =>
    (z.1,z.2.2.balance.earned,Credit.due z.2.2,z.2.2.outside)
def settle (n : Nat) := totals (actual (remit n))

theorem beforePayment :
    (charge file 1000)=⟨3,1,2,.derived 2,4,5,.doAct,.money 9,10⟩ ∧
    totals file=[(true,21,21,0)] ∧
    totals {file with terms:=personal}=[(false,20,20,0)] ∧
    totals {file with terms:={both with stipulation:=.no}}=[(false,20,20,0)] ∧
    totals {file with terms:=law}=[(true,21,21,0)] ∧
    (true,21,21,0) ∈ totals {file with terms:=pending} ∧
    (false,20,20,0) ∈ totals {file with terms:=pending} ∧
    totals {file with responsible:=false}=[(true,20,20,0)] ∧
    totals {file with appliesTo:={debt with creditor:=6}}=[] ∧
    totals {file with key:=2}=[] := by
  repeat' first | apply And.intro | rfl | decide

theorem between :
    settle 10=[(true,20,10,0)] ∧
    settle 5=[(true,21,16,0)] ∧
    settle 6=[(true,20,14,0)] ∧ openingBase (actual (remit 6)) 1000 1000 true false=4 ∧
    settle 15=[(true,20,10,5)] ∧
    totals {actual (remit 15) with carry:=.yes}=[(true,20,5,0)] ∧
    totals (actual {remit 10 with what:=⟨4,4,5,.money 9,10⟩})=[(true,21,21,0)] ∧
    totals (actual {remit 10 with what:=⟨3,4,7,.money 9,10⟩})=[(true,21,21,0)] ∧
    totals (actual {remit 10 with what:=⟨3,4,5,.money 8,10⟩})=[(true,21,21,0)] ∧
    totals (actual {remit 10 with what:=⟨2,4,5,.money 9,10⟩})=[] ∧
    totals (actual {remit 10 with time:=⟨3,5⟩})=[] ∧
    totals (actual {remit 10 with time:=⟨4,0⟩})=[] ∧
    totals {file with payments:=[remit 3,{remit 7 with time:=⟨3,7⟩}]}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Compound.Pair.Tests
