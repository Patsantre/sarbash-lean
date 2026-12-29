import Dogma.CashFraction
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Plural.ShareBack.Fraction.Cash.Check
open Contract.Tests (allThree beforePay afterPay furniture)
open Fraction.Tests (sample)
open Pair (wire)

def four (o : Object := .money 1) : Entry :=
  let b : Passive.Debt := ⟨{trio with group:={trio.group with payers:=⟨10,[11,12,13]⟩},face:=5,object:=o},{agreed:=true}⟩
  ⟨b,10,⟨2,5⟩,[Passive.Trials.act 1 (.paid 10 20 o 3),
    Passive.Trials.act 2 (.paid 10 20 o 4)],.yes,.ordinary⟩

def item := four (.money 1)
def bill : Statement := ⟨⟨5,4⟩,[11,12,13],⟨5,4⟩,⟨15,4⟩⟩
def empty := {item with steps:=[]}
theorem five :
    inspect item .yes []=some bill ∧
    totalBack empty=bill.together ∧ inspect empty .yes []=none ∧
    inspect {item with steps:=[wire 1 10 20 3]} .yes []=none ∧
    inspect {item with steps:=[wire 1 10 20 3,wire 2 11 20 4]} .yes []=none ∧
    inspect {item with steps:=item.steps++[furniture]} .yes []=none ∧
    inspect (four (.thing 1)) .yes []=none ∧
    inspect {item with expense:=.unknown} .yes []=none ∧
    inspect {item with terms:=.unknown} .yes []=none ∧
    inspect item .unknown []=none := by
  repeat' first | apply And.intro | rfl

def late := {sample with t:=⟨2,5⟩}
theorem notByOrder :
    inspect sample .yes []=some ⟨⟨1200,3⟩,[11,12],⟨1200,3⟩,⟨2400,3⟩⟩ ∧
    inspect sample .yes (allThree afterPay)=inspect sample .yes [] ∧
    inspect late .yes (allThree afterPay)=none ∧
    inspect sample .yes (allThree beforePay)=none ∧
    inspect late .yes (allThree beforePay++allThree afterPay)=none ∧
    inspect late .yes (allThree afterPay++allThree beforePay)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Cash.Check
