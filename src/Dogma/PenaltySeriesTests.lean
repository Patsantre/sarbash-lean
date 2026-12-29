import Dogma.PenaltyEqual
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
set_option maxRecDepth 23000
namespace Trial
open Penalty.Tests (fee cut)
open Forfeit.Trials (allDays)
def wire (i pos amount : Nat) : Row :=
  ⟨i,4,⟨3,pos⟩,25,true,8,2,3,.money 1,amount⟩
def first := wire 81 2 13
def finish := wire 82 3 17
def short := wire 82 3 16
def extra := wire 82 3 20
def late := wire 83 4 2
def both := [first,finish]
def fine := award Penalty.Tests.account fee
def check (xs : List Row) (x:=fine) (t:=cut) (m:=Measure.exact) :=
  (fromHistory m Penalty.Tests.account allDays x xs t).map (List.map Item.time)
def statement (xs : List Row) (t : Moment) :=
  settlement Penalty.Tests.account allDays 3 8 t (received (tape xs t))
def accepted := some [Moment.mk 3 3]
def firstDate := Moment.mk 3 2
def lastDate := Moment.mk 3 3

theorem inParts :
    check both=accepted ∧ check [wire 89 3 30]=accepted ∧ check [wire 99 3 30] fine firstDate=some [] ∧
    check both fine firstDate=some [] ∧ check both fine lastDate=accepted ∧
    statement both firstDate=some ⟨13,17,0⟩ ∧ statement both lastDate=some ⟨30,0,0⟩ ∧
    check [first,short]=some [] ∧ statement [first,short] cut=some ⟨29,1,0⟩ ∧
    check [first,extra]=some [] ∧ check [first,extra] fine cut .withExcess=accepted ∧
    statement [first,extra] cut=some ⟨30,0,3⟩ ∧
    check (both++[late])=accepted ∧ statement (both++[late]) cut=some ⟨30,0,2⟩ ∧
    check [wire 80 1 5,wire 81 2 8,finish]=accepted ∧
    check [first,{finish with time:=⟨4,3⟩}]=some [⟨4,3⟩] ∧
    check [first,{finish with time:=⟨5,3⟩}] fine ⟨6,0⟩=none ∧
    inspect .exact fine [first,{finish with time:=⟨5,3⟩}] ⟨6,0⟩=some [{finish with time:=⟨5,3⟩}] := by
  repeat' first | apply And.intro | rfl

def ended (pos : Nat) := {fine with suit:={fine.suit with completed:=some ⟨3,pos⟩}}
def ordinary := {fine with terms:={fine.terms with intent:=.ordinary}}
def shifted := {fine with terms:={fine.terms with atTime:=⟨3,3⟩}}
def otherPaper := {first with what:={first.what with paper:=72}}
def altered (d : Delivery) := {finish with what:={finish.what with cash:=d}}
def older := {first with time:=⟨3,0⟩}
theorem decision :
    check both (ended 2)=some [] ∧ check both (ended 3)=some [] ∧ check both (ended 4)=accepted ∧
    check both ordinary=some [] ∧ check both shifted=some [] ∧
    check both {fine with terms:={fine.terms with both:=false}}=some [] ∧
    check [otherPaper,finish]=some [] ∧ statement [otherPaper,finish] cut=some ⟨30,0,0⟩ ∧
    check [first,{finish with what:={finish.what with reached:=false}}]=some [] ∧
    check [first,{finish with deal:=11}]=some [] ∧
    check [first,altered {finish.what.cash with recipient:=9}]=some [] ∧
    check [first,altered {finish.what.cash with giver:=9}]=some [] ∧
    check [first,altered {finish.what.cash with object:=.money 8}]=some [] ∧
    check [first,altered {finish.what.cash with forKey:=7}]=some [] ∧
    check [first,{finish with uid:=81}]=none ∧ check [finish,first]=none ∧
    check [first,{finish with time:=⟨3,2⟩}]=none ∧ check [older,finish]=none ∧
    check (both++[{late with uid:=81}]) fine lastDate=accepted ∧
    check (both++[{late with uid:=81}])=none ∧
    check both {fine with fine:={fine.fine with units:=29}}=none ∧
    check both {fine with suit:={fine.suit with due:=⟨1,0⟩}}=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Redress.Release.Penalty.Series
