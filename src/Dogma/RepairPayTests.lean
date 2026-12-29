import Dogma.RepairPay
import Dogma.RepairRightsTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 3200
namespace Dogma.Redress.Replacement.Repair.Pay.Tests
open Rights.Tests (bill self repair block)
open Actual (u)
def wire (i ident start size : Nat) : Applied :=
  ⟨⟨100+i,4,u i,⟨ident,2,3,.money 1,size⟩⟩,block start size⟩

def a := wire 4 60 0 40
def b := wire 5 61 45 35
def c := wire 6 60 40 20
def d := wire 6 60 40 5
def all := [a,b,c]
def read (es : Log) (j:=7) := answers .specific bill es (u j)
def just (p : Applied) := read [p]
def alter (v : Delivery) := just {a with paid:={a.paid with what:=v}}

theorem three :
    read all 2=[] ∧ read all 3=[(true,⟨80,0,0,80,0⟩)] ∧
    read all 4=[(true,⟨80,40,40,40,0⟩)] ∧
    read all 5=[(true,⟨80,75,75,5,0⟩)] ∧
    read all 6=[(true,⟨80,95,80,0,15⟩)] ∧
    read [a,b,d]=[(true,⟨80,80,80,0,0⟩)] ∧
    read [a,b,wire 6 60 45 5]=[(true,⟨80,80,75,5,5⟩)] ∧
    read [a,b,wire 6 61 45 5]=[(true,⟨80,80,75,5,5⟩)] := by
  repeat' first | apply And.intro | rfl

def bad (v : Item Delivery) := just {a with paid:=v}
theorem entries :
    alter {a.paid.what with giver:=5}=[] ∧ alter {a.paid.what with recipient:=5}=[] ∧
    alter {a.paid.what with units:=39}=[] ∧ alter {a.paid.what with object:=.money 2}=[] ∧
    alter {a.paid.what with forKey:=61}=[] ∧ alter {a.paid.what with forKey:=45}=[] ∧
    bad {a.paid with deal:=8}=[] ∧ bad {a.paid with time:=u 3}=[] ∧
    bad {a.paid with uid:=20}=[] ∧ bad {a.paid with uid:=21}=[] ∧
    bad {a.paid with uid:=22}=[] ∧ bad {a.paid with uid:=41}=[] ∧
    just {a with pieces:=0::block 0 39}=[] ∧ just (wire 4 60 0 0)=[] ∧
    read [a,b,a]=[] ∧ read [b,a]=[] ∧ read [a,wire 4 61 45 2]=[] ∧
    read [a,{b with paid:={b.paid with uid:=104}}]=[] ∧
    read [a,wire 9 77 0 1]=[(true,⟨80,40,40,40,0⟩)] ∧
    read [a,wire 9 77 0 1] 9=[] := by
  repeat' first | apply And.intro | rfl

def worlds (v : Rights.Basis) (j : Evidence) (es : Log) :=
  answers v {bill with liable:=j} es (u 7)
def stale := {repair with cost:={repair.cost with payments:=
  [Billing.Tests.wire 40 1,Billing.Tests.wire 40 2,Billing.Tests.wire 1 5]}}
def later := {bill with expense:=some stale}
theorem ground :
    worlds .specific .unknown [a]=[(false,⟨60,40,40,20,0⟩),(true,⟨80,40,40,40,0⟩)] ∧
    worlds .specific .unknown [a,b]=[(true,⟨80,75,75,5,0⟩)] ∧
    worlds .specific .no [a,b]=[] ∧
    worlds .specific .conflict []=[] ∧
    worlds .general .unknown []=[(false,⟨0,0,0,0,0⟩),(true,⟨80,0,0,80,0⟩)] ∧
    worlds .general .no [a]=[] ∧
    transferred (before [a,b] (u 7))=75 ∧
    answers .general self [wire 4 60 0 25,b] (u 7)=[(true,⟨60,60,60,0,0⟩)] ∧
    answers .specific later [a] (u 4)=[(true,⟨80,40,40,40,0⟩)] ∧
    answers .specific later [a] (u 5)=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Pay.Tests
