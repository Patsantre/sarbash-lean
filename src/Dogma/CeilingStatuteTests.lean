import Dogma.CeilingStatute
set_option autoImplicit false
namespace Dogma.Redress.Cap.Statute.Tests
open Cap.Trials (law entry t b injury record breachAt loss)

def ceiling (n : Nat) := {law n with area:=.activity 1}
def actualOnly := {ceiling 80 with actualOnly:=true}
def amount (s : Law) (f:=Evidence.yes) :=
  payable .business .text (breachAt f) t injury .author entry (some s)
    {b with cap:=100} record

theorem reduction :
    amount (ceiling 80)=some 80 ∧ amount (law 80)=some 80 ∧
    amount (ceiling 100)=some 100 ∧ amount (ceiling 105)=some 100 ∧
    amount {ceiling 80 with area:=.kind 18}=some 100 ∧
    amount {ceiling 80 with area:=.activity 2}=some 100 ∧
    amount {ceiling 80 with area:=.breach 17 .missing}=some 80 ∧
    amount {ceiling 80 with area:=.breach 17 .defective}=some 100 ∧
    amount {ceiling 80 with item:=.penalty}=some 100 ∧
    amount actualOnly=some 40 ∧ amount {actualOnly with upper:=none}=some 40 ∧
    amount {actualOnly with upper:=some 30}=some 30 ∧
    amount (ceiling 80) .unknown=none ∧ amount (ceiling 80) .no=none ∧
    statutory (loss 100) (some {actualOnly with upper:=none})=100 := by
  repeat' first | apply And.intro | rfl

theorem versions :
    possible entry (ceiling 80) .unknown=[(false,100),(true,80)] ∧
    possible entry (ceiling 80) .no=[(false,100)] ∧
    possible entry (ceiling 80) .conflict=[] ∧
    possible entry (ceiling 110) .unknown=[(false,100),(true,100)] ∧
    possible {entry with publicNeed:=false,highRisk:=false}
      (ceiling 80) .unknown=[(false,100),(true,80)] ∧
    possible entry {ceiling 80 with area:=.activity 2} .yes=[(true,100)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cap.Statute.Tests
