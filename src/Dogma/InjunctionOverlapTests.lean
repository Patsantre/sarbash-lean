import Dogma.InjunctionOverlapMoney
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7200000
namespace Dogma.Injury.Restraint.Decision.Incident.Crossing.Tests
open Again.Tests (previous m money)

def sale (u : Moment) : Again.Suit :=
  {Decision.Trials.sale with terms:={Decision.Trials.sale.terms with start:=u}}
def c := titleOf (sale ⟨3,1⟩)
def s := ofLot (sale ⟨3,1⟩) previous
def a : Sheet := ⟨s,m.loss,m.known,.yes⟩
def book (q : Sheet) (ps : List (Item Delivery)) : Book :=
  ⟨q.signal,[q.signal],[q],ps⟩
def test (q : Sheet) (ps : List (Item Delivery) := []) (x := c) :=
  review .throughout (book q ps) .continuing x .yes q

theorem before :
    c.first=⟨3,1⟩ ∧ s.first=⟨3,0⟩ ∧ a.loss.atTime=⟨4,0⟩ ∧
    combined (book a []) .continuing c .yes a=(some (model c),none) ∧
    test a=(some (model c),some ⟨0,2,0⟩) ∧
    test a=joint .holder .continuing .yes (sale ⟨3,1⟩) previous m ∧
    test a [money 1]=joint .holder .continuing .yes (sale ⟨3,1⟩) previous
      {m with payments:=[money 1]} := by
  repeat' first | apply And.intro | rfl

def lossAt (t : Moment) := {a with loss:={a.loss with atTime:=t}}
def stopAt (t : Moment) := {a with signal:={s with untilAt:=t}}
theorem edges :
    test (lossAt ⟨3,0⟩)=(some (model c),none) ∧
    test (lossAt ⟨3,1⟩)=(some (model c),some ⟨0,2,0⟩) ∧
    test (stopAt ⟨3,1⟩)=(none,none) ∧
    test (stopAt ⟨5,2⟩)=(none,some ⟨0,2,0⟩) ∧
    test {a with signal:={s with occurred:=false,risk:=.yes}}=(some (model c),none) ∧
    test {a with liability:=.unknown}=(some (model c),none) ∧
    test {a with loss:={m.loss with linked:=false}}=(some (model c),none) := by
  repeat' first | apply And.intro | rfl

def early := {money 1 with time:=⟨3,9⟩}
def partial1 := {money 1 with time:=⟨4,0⟩,uid:=49}
theorem paid :
    test a [early]=(some (model c),some ⟨0,2,0⟩) ∧
    test a [partial1]=(some (model c),some ⟨1,1,0⟩) ∧
    test a [partial1,money 1]=(some (model c),some ⟨2,0,0⟩) ∧
    test a [partial1,{money 1 with uid:=49}]=(some (model c),none) ∧
    test a [money 2]=(some (model c),some ⟨2,0,0⟩) ∧
    test a [{money 2 with time:=⟨5,2⟩}]=(some (model c),some ⟨0,2,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Restraint.Decision.Incident.Crossing.Tests
