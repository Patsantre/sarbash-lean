import Dogma.TheftSettlement
import Dogma.TheftReasonTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8200000
namespace Dogma.Impediment.Delay.Theft.Reason.Settlement.Tests
open Redress.Delay
def full := {Theft.Tests.adjacent with atCut:=⟨8,4⟩}
def pending := {Reason.Tests.sample with atCut:=⟨8,4⟩}
def transfer (id stamp sum : Nat) : Item Delivery := ⟨id,17,⟨8,stamp⟩,⟨11,3,2,.money 1,sum⟩⟩
def first := transfer 51 1 17
def last := transfer 52 4 23
def details (x : Case) (u : Onset) (ps : List (Item Delivery)) :=
  (review .tieRemains u .difference .established x (substantiated x) ps).map fun ys =>
    ys.map fun z => (z.reason.byDelay,z.reason.byTheft,z.receipt,z.account)
def both := details full .late

theorem alternatives :
    full.price.damage.atTime=⟨8,0⟩ ∧
    both [first]=some [(true,true,17,⟨17,23,0⟩)] ∧
    details pending .liable [first]=some [(false,false,17,⟨0,0,17⟩),(false,true,17,⟨17,23,0⟩)] ∧
    details pending .late [first]=some [(false,true,17,⟨17,23,0⟩),(false,true,17,⟨17,23,0⟩)] ∧
    both [first,last]=some [(true,true,40,⟨40,0,0⟩)] ∧
    both [first,transfer 52 4 24]=some [(true,true,41,⟨40,0,1⟩)] := by
  repeat' first | apply And.intro | rfl

theorem timing :
    both [first,first]=none ∧ both [first,{last with uid:=51}]=none ∧
    both [first,{last with time:=first.time}]=none ∧
    both [first,{last with time:=⟨8,5⟩}]=both [first] ∧
    both [transfer 50 0 23,first]=both [first] ∧
    both [first,{last with what:={last.what with forKey:=7}}]=both [first] ∧
    both [first,{last with what:={last.what with object:=.money 2}}]=both [first] ∧
    both [first,{last with what:={last.what with recipient:=3}}]=both [first] ∧
    both [first,{last with what:={last.what with giver:=2}}]=both [first] := by
  repeat' first | apply And.intro | rfl

end Dogma.Impediment.Delay.Theft.Reason.Settlement.Tests
