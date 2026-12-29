import Dogma.ReplaceOther
import Dogma.ReplaceTrials
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 17000000
namespace Dogma.Injury.Replace.Other.Tests
open Redress.Fault.Trials (day)
open Redress.Chattel.Trials (breach)
open Replace.Trials (contract newDeal newPrice r)
def charge := Resale.laterLoss Resale.next 2 true []
def file : File :=
  ⟨contract,breach,charge,.independent 81,day 10,true,[7,9],day 11,31,[],day 13⟩
def pay (i k n : Nat) : Item Delivery := ⟨i,4,⟨12,i⟩,⟨k,2,6,.money 1,n⟩⟩
def p := pay 51 31 3
def q := pay 52 43 1
def see (f : File) (a : Access) :=
  (joined f r a [newPrice 7 11] none).map (fun z =>
    (z.2.difference.openAmount,z.2.difference.extra,z.2.more.openAmount))
def purchased (es) := see {file with paid:=es} (.agreed newDeal)
def indexed (es) := see {file with paid:=es} .absent
def own (f : File) := (still f).map Bond.units
theorem preserve :
    purchased []=[(3,0,2)] ∧ indexed []=[(3,0,2)] ∧
    purchased [p]=[(0,0,2)] ∧ indexed [p]=[(0,0,2)] ∧
    purchased [p,q]=[(0,0,1)] ∧ indexed [p,q]=[(0,0,1)] ∧
    purchased [pay 51 31 4]=[(0,1,2)] ∧ indexed [pay 51 31 4]=[(0,1,2)] ∧
    purchased [p,p]=[] ∧ indexed [q,p]=[] ∧
    purchased [p,{q with what:={q.what with giver:=7}}]=[(0,0,2)] ∧
    indexed [p,{q with what:={q.what with recipient:=9}}]=[(0,0,2)] ∧
    indexed [p,{q with what:={q.what with object:=.money 9}}]=[(0,0,2)] ∧
    purchased [p,{q with time:=day 14}]=[(0,0,2)] ∧
    purchased [{p with time:=day 11}]=[] ∧
    see file .uncertain=[] ∧ own file=some 2 ∧
    see file (.agreed {newDeal with each:=7})=[(0,0,2)] := by
  repeat' first | apply And.intro | rfl

theorem identity :
    own {file with classified:=.price}=none ∧ own {file with classified:=.freight}=none ∧
    own {file with classified:=.surcharge}=none ∧
    own {file with classified:=.independent 9,loss:={charge with id:=72}}=none ∧
    own {file with loss:={charge with victim:=7}}=none ∧
    own {file with loss:={charge with responsibleFor:=6}}=none ∧
    own {file with loss:={charge with obligation:=8}}=none ∧
    own {file with loss:={charge with currency:=9}}=none ∧
    own {file with loss:={charge with linked:=false}}=none ∧
    own {file with known:=day 8}=none ∧ own {file with known:=day 12}=none ∧
    see {file with priceId:=43} .absent=[] ∧
    see {file with incident:={breach with event:=day 8}} .absent=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Other.Tests
