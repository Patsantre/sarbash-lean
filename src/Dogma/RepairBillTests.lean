import Dogma.RepairBill
import Dogma.RepairActionTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Replacement.Repair.Billing.Tests
open Repair.Tests (norm c g hire own time)
open Repair.Actual (record u)

def plan (j : Job) : Order := ⟨norm,c,j,g,record j⟩
def k := plan hire
def s := plan own
def inv : Item Invoice := ⟨21,8,time 3,⟨10,45,3,5,.task 1,false,1,80,true,true⟩⟩
def wire (n i : Nat) (toWhom:=5) : Item Delivery :=
  ⟨40+i,8,u i,⟨45,3,toWhom,.money 1,n⟩⟩
def bills : Cost := ⟨inv,65,5,60,[wire 40 1,wire 40 2]⟩
def piece (v : View) (t : Moment) := amount v k bills t
def ok (p : Cost) := amount .spent k p (u 9)
def bad (v : Invoice) := ok {bills with invoice:={inv with what:=v}}
def entry (p : Item Delivery) := ok {bills with payments:=[p]}

theorem dates :
    piece .binding (time 1)=none ∧ piece .binding (time 2)=none ∧
    piece .binding (time 3)=some 60 ∧ piece .spent (time 3)=some 0 ∧
    piece .binding (u 1)=some 60 ∧ piece .spent (u 1)=some 35 ∧
    piece .spent (u 2)=some 60 ∧ piece .binding (u 2)=some 60 ∧
    entry (wire 5 1)=some 0 ∧ entry (wire 6 1)=some 1 ∧
    entry (wire 64 1)=some 59 ∧ entry (wire 65 1)=some 60 ∧
    entry (wire 66 1)=some 60 ∧
    ok {bills with necessity:=90}=some 75 ∧ ok {bills with saving:=100}=some 0 := by
  repeat' first | apply And.intro | rfl

theorem document :
    bad {inv.what with binding:=false}=none ∧ bad {inv.what with causal:=false}=none ∧
    bad {inv.what with supplier:=7}=none ∧ bad {inv.what with amount:=81}=none ∧
    bad {inv.what with amount:=79}=none ∧ bad {inv.what with currency:=9}=none ∧
    bad {inv.what with charged:=4}=none ∧ bad {inv.what with job:=7}=none ∧
    ok {bills with invoice:={inv with deal:=9}}=none ∧
    ok {bills with invoice:={inv with time:=time 2}}=none ∧
    ok {bills with claim:=7}=none ∧ ok {bills with claim:=45}=none ∧
    entry (wire 5 1 6)=none ∧ entry (wire 81 1)=none ∧
    entry {wire 5 1 with uid:=20}=none ∧ entry {wire 5 1 with deal:=7}=none ∧
    entry {wire 5 1 with time:=time 3}=none ∧
    ok {bills with payments:=[wire 30 1,wire 51 2]}=none ∧
    ok {bills with payments:=[wire 30 1,wire 30 1]}=none ∧
    ok {bills with payments:=[wire 30 2,wire 30 1]}=none := by
  repeat' first | apply And.intro | rfl

def materials (who n : Nat) :=
  let v := {inv with what:={inv.what with supplier:=who,materials:=true,amount:=30}}
  amount .spent s {bills with invoice:=v,payments:=[wire n 1 who]} (u 2)
theorem ownCost :
    materials 6 30=some 25 ∧ materials 6 22=some 17 ∧
    materials 3 30=none ∧ materials 2 30=none ∧
    amount .binding s bills (u 2)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Billing.Tests
