import Dogma.RepairRights
import Dogma.RepairBillTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 2400
namespace Dogma.Redress.Replacement.Repair.Rights.Tests
open Repair.Tests (hire own)
open Billing.Tests (k s bills inv wire)
open Actual (u z)

def block (n k : Nat) := (List.range k).map (n+·)
def repair : Expense := ⟨Billing.Tests.bills,block 0 60⟩
def x : Loss := ⟨61,4,7,3,2,u 0,true,1,35⟩
def extra : Another := ⟨x,block 45 35⟩
def bill : Case := ⟨k,u 3,.complete .finishWork z,.spent,some repair,[extra],.yes⟩

def check (a : Another) := amounts .specific {bill with others:=[a]}
def charged (l : List Another) := amounts .specific {bill with others:=l}
def alone := {bill with expense:=none}
def extraOnly (l : List Another) := amounts .specific {alone with others:=l}
def also : Another := ⟨{x with id:=62,units:=6},block 79 6⟩

theorem combine :
    check extra=[(true,80)] ∧ check ⟨x,block 60 35⟩=[(true,95)] ∧
    check ⟨x,block 0 35⟩=[(true,60)] ∧ charged []=[(true,60)] ∧
    extraOnly [extra]=[(true,35)] ∧
    charged [extra,also]=[(true,85)] ∧ charged [also,extra]=[(true,85)] ∧
    extraOnly [extra,also]=[(true,40)] ∧
    charged [extra,{extra with loss:={x with id:=62}}]=[(true,80)] := by
  repeat' first | apply And.intro | rfl

def invalid (e : Loss) := check {extra with loss:=e}
theorem bound :
    invalid {x with victim:=4}=[] ∧ invalid {x with responsibleFor:=3}=[] ∧
    invalid {x with obligation:=8}=[] ∧ invalid {x with deal:=9}=[] ∧
    invalid {x with atTime:=u 4}=[] ∧ invalid {x with linked:=false}=[] ∧
    invalid {x with id:=60}=[] ∧ invalid {x with currency:=8}=[] ∧
    invalid {x with units:=34}=[] ∧
    check {extra with pieces:=45::block 45 34}=[] ∧
    charged [extra,extra]=[] ∧
    amounts .specific {bill with starts:=.complete .beginWork {z with uid:=41}}=[] ∧
    amounts .general {bill with order:={k with rule:=.synopsis}}=[] := by
  repeat' first | apply And.intro | rfl

def basis (v : Basis) (e : Evidence) := amounts v {bill with liable:=e}
theorem general :
    basis .specific .unknown=[(false,60),(true,80)] ∧
    basis .general .unknown=[(false,0),(true,80)] ∧
    basis .specific .no=[(false,60)] ∧ basis .general .no=[(false,0)] ∧
    basis .general .conflict=[] ∧ basis .general .yes=[(true,80)] := by
  repeat' first | apply And.intro | rfl

def material := {inv with what:={inv.what with supplier:=6,materials:=true,amount:=30}}
def ownCost : Expense :=
  ⟨{Billing.Tests.bills with invoice:=material,payments:=[wire 30 1 6]},block 0 25⟩
def self : Case := {bill with order:=s,starts:=.complete .finishWork (Actual.result own),expense:=some ownCost}
theorem ownRepair :
    amounts .general self=[(true,60)] ∧
    amounts .general {self with starts:=.complete .finishWork z}=[] ∧
    amounts .general {self with others:=[]}=[(true,25)] ∧
    amounts .general {self with expense:=none}=[(true,35)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Rights.Tests
