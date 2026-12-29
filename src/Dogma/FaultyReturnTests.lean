import Dogma.FaultyReturn
set_option autoImplicit false
namespace Dogma.Accepted.Back.Tests
open Redress.Release.InstalmentChecks (splitBill unit)

def t8 := Moment.mk 5 8
def t9 := Moment.mk 5 9
def last : Item Sum := {loss with time:=t8}
def lateFile := {accepted with awards:=[unit 3,unit 7,last]}
def later : Paper := ⟨98,5,t9,⟨3,19,6,8,.thing 12,50,20,10,true,true⟩⟩
def showAt (f : File) (k := t8) (g : Option Paper := none) :=
  verdict f k g

theorem time :
    showAt splitBill t=some (.ended,.remains,none) ∧
    showAt lateFile ⟨5,5⟩=none ∧
    showAt lateFile t=some (.ended,.noConclusion,none) ∧
    showAt lateFile ⟨5,7⟩=some (.ended,.noConclusion,none) ∧
    showAt lateFile t8=some (.ended,.remains,none) ∧
    bothBefore lateFile=false ∧
    showAt {lateFile with awards:=[unit 3,unit 7,{last with what:={last.what with recipient:=9}}]}=
      some (.ended,.noConclusion,none) ∧
    showAt {lateFile with awards:=[unit 3,unit 7,{last with uid:=11}]} t=some (.ended,.noConclusion,none) ∧
    showAt {lateFile with awards:=[unit 3,unit 7,{last with uid:=11}]} t8=none := by
  repeat' first | apply And.intro | rfl

def request (g : Paper) := showAt lateFile t9 (some g)
def paid := some (State.ended,State.remains,(none : Option Bond))
theorem why :
    request later=some (.ended,.remains,some ⟨19,5,98,.agreement,20,10,.doAct,.thing 12,50⟩) ∧
    showAt lateFile t8 (some later)=paid ∧
    request {later with what:={later.what with buyerAgreed:=false}}=paid ∧
    request {later with what:={later.what with seller:=30}}=paid ∧
    request {later with what:={later.what with received:=18}}=paid ∧
    request {later with what:={later.what with units:=51}}=paid ∧
    request {later with what:={later.what with object:=.thing 14}}=paid ∧
    request {later with time:=⟨5,1⟩}=paid ∧
    request {later with uid:=last.uid}=none ∧
    request {later with time:=t8}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Accepted.Back.Tests
