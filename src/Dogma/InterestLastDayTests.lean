import Dogma.InterestLastDay
import Dogma.InterestWindowTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
namespace Dogma.Overdue.Period.Tests
open Overdue.Trials (remittance)
def x := remittance 5 3 12 3500
def y := {remittance 5 4 0 6500 with uid:=18}
def two (e : Item Delivery) := {hold with book:={hold.book with payments:=[x,e]}}
def cutoff := prices [Trials.rate 7 3 4 3 36500]
def unknown (d : Nat) :=
  if d=5 then Evidence.unknown else .yes
theorem finish :
    ordinary (two y) cutoff=some 165 ∧
    ordinary (two {y with time:=⟨4,17⟩}) cutoff=some 165 ∧
    ordinary (two {y with time:=⟨5,0⟩}) cutoff=none ∧
    ordinary (two {y with time:=⟨5,0⟩})=some 230 ∧
    ordinary (two {y with what:={y.what with recipient:=8}})=some 230 ∧
    ordinary (two {y with uid:=17})=none ∧
    ordinary (two {y with what:={y.what with units:=6501}}) cutoff=some 165 ∧
    bill .quotation (two y) unknown cutoff 365 (fun _ => 365)=some 165 ∧
    bill .quotation (two y) (fun d => if d=4 then .unknown else .yes) cutoff 365 (fun _ => 365)=none ∧
    bill .quotation (two y) (fun d => if d=4 then .no else .yes) one 365 (fun _ => 365)=some 100 := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Tests
