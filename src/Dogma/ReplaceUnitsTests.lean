import Dogma.ReplaceFreight
import Dogma.ReplaceTrials
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 13000000
namespace Dogma.Injury.Replace.Units.Tests
open Redress.Fault.Trials (day)
open Replace.Trials (newPrice contract stop far newDeal r)
def four :=
  let b := {contract.duty with units:=4}
  {contract with duty:=b,venue:={contract.venue with claim:=b}}
def first : Item Delivery := ⟨11,4,stop,⟨6,2,6,.thing 81,1⟩⟩
def second := {first with uid:=12,time:=⟨8,3⟩}
def file (xs : List (Item Delivery)) : File := ⟨four,xs,day 11,day 11⟩
def balances (xs) (a := Access.absent) (u := r) :=
  (select (file xs) u a [newPrice 7 11] none).map (fun z =>
    (z.replaced,z.indexed,z.uncovered,z.additional))
def buy (n : Nat) (p := 11) := Access.agreed {newDeal with qty:=n,each:=p}
def wrong (e : Delivery) := balances [{first with what:=e}]

theorem quantity :
    balances []=[(0,4,0,12)] ∧ balances [first]=[(0,3,0,9)] ∧
    balances [first,second]=[(0,3,0,9)] ∧ balances [second]=[(0,4,0,12)] ∧
    balances [first,first]=[] ∧ balances [second,first]=[] ∧
    balances [{first with time:=⟨2,0⟩}]=[] ∧
    balances [{first with what:={first.what with units:=4}}]=[] ∧
    wrong {first.what with recipient:=5}=[(0,4,0,12)] ∧
    wrong {first.what with object:=.thing 82}=[(0,4,0,12)] ∧
    wrong {first.what with forKey:=5}=[(0,4,0,12)] ∧
    balances [first] (buy 3)=[(3,0,0,9)] ∧ balances [first] (buy 4)=[] ∧
    balances [first] .uncertain=[] ∧ balances [first] (buy 2)=[(2,1,0,9)] ∧
    balances [first] (buy 2 6)=[(2,1,0,0)] ∧
    balances [first] (buy 2 6) {r with pool:=.independent}=[(2,1,0,3)] ∧
    balances [first] (buy 2) {r with plan:=.deals}=[(2,0,1,6)] := by
  repeat' first | apply And.intro | rfl

def row (v : Charges) (qs := [newPrice 12 9]) :=
  (amount v (file [first]) r qs (some {far with freight:=3,other:=1})).map Prod.snd

theorem freight :
    row ⟨.unitPrice,.unitPrice⟩=[15] ∧ row ⟨.shipment,.unitPrice⟩=[9] ∧
    row ⟨.unitPrice,.shipment⟩=[13] ∧ row ⟨.shipment,.shipment⟩=[7] ∧
    row ⟨.unitPrice,.unitPrice⟩ [newPrice 7 10,newPrice 12 9]=[6] ∧
    row ⟨.shipment,.shipment⟩ [newPrice 7 10,newPrice 12 9]=[6] ∧
    row ⟨.shipment,.shipment⟩ [newPrice 7 9,newPrice 7 10,newPrice 12 9]=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Units.Tests
