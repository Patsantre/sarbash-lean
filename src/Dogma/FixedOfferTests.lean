import Dogma.FixedOffer

set_option autoImplicit false
namespace Dogma.Timing.Fixed.Tests
open DefaultTime

def money := DemandTime.b
def forty := {offered.act with uid:=8,time:=⟨4,0⟩,what:={offered.act.what with units:=40}}
def record (d n : Nat) : Record :=
  ⟨money,base.places,[forty],true,{offered.act with time:=⟨d,1⟩,what:={offered.act.what with units:=n}},1⟩
def range : Term := ⟨.custom,money,.days 5 7⟩
def tryAt (d n : Nat) := answer (record d n) range .refused
theorem lastDay :
    tryAt 4 60=none ∧ tryAt 5 60=some (false,true) ∧
    tryAt 7 60=some (false,true) ∧ tryAt 8 60=none ∧
    tryAt 6 59=none ∧ tryAt 6 61=none ∧ tryAt 6 100=none ∧
    answer (record 5 60) range .waiting=some (false,false) ∧
    answer (record 5 60) range .received=some (true,false) ∧
    answer {record 5 60 with whereAt:=2} range .refused=none ∧
    answer {record 5 60 with complete:=false} range .refused=none ∧
    answer {record 5 60 with history:=[forty,{forty with time:=⟨6,2⟩}]} range .refused=
      some (false,true) ∧
    answer {record 6 60 with history:=[forty,{forty with time:=⟨6,0⟩}]} range .refused=none ∧
    answer {record 6 60 with history:=[{forty with time:=⟨6,1⟩}]} range .refused=none ∧
    answer (record 5 60) {range with claim:={money with debtor:=11}} .refused=none := by
  repeat' first | apply And.intro | rfl

def offer (o : Object) (d : Nat) : Record :=
  {record d 100 with claim:={money with object:=o},history:=[],proposal:={offered.act with time:=⟨d,1⟩,what:={offered.act.what with object:=o}}}
def sale : Term := ⟨.agreement,{money with object:=.thing 8},.date 3⟩
def mail : Term := ⟨.legislation,{money with object:=.service 9},.days 3 5⟩
theorem terms :
    within (offer (.thing 8) 3) sale=true ∧
    within (offer (.thing 8) 4) sale=false ∧
    within (offer (.service 9) 3) mail=true ∧
    within (offer (.service 9) 5) mail=true ∧
    within (offer (.service 9) 3) sale=false ∧
    within (record 6 60) {range with origin:=.ordinary}=true ∧
    within (record 6 60) {range with span:=.days 7 5}=false := by decide
end Dogma.Timing.Fixed.Tests
