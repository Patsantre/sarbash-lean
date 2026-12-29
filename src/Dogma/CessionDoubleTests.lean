import Dogma.CessionDoubleCost
import Dogma.CessionBankStageTests
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 14500
namespace Dogma.Cession.Bank.Price.Pair.Tests
open Bank.Tests (assignment remit booking)
open Price.Test (file menu charge a b)
open Mail.Trials (inbox x endDay)

def joint := {file with placement:=assignment 80}
def fst : Line := ⟨remit,booking,menu 8,charge 8⟩
def snd : Line := ⟨{remit with id:=81, ordered:=⟨9,3⟩},
    {booking with id:=82,order:=81,booked:=⟨9,4⟩},menu 8,{charge 8 with posting:=82}⟩
def result (xs : List Row) (u := joint) (r := snd) :=
  (two u fst r .paragraph endDay (inbox [x]) xs).map fun z =>
    (z.1.2.openSum,z.2.2.openSum)

theorem division :
    result []=some (6,6) ∧ result [⟨a,some 51⟩]=some (2,6) ∧
    result [⟨a,some 81⟩]=some (6,2) ∧
    result [⟨a,some 51⟩,⟨b,some 81⟩]=some (2,4) ∧
    result [⟨a,some 51⟩,⟨b,some 51⟩]=some (0,6) ∧
    result [⟨a,some 51⟩,⟨a,some 81⟩]=none ∧
    result [⟨a,some 51⟩,⟨{b with uid:=a.uid},some 81⟩]=none ∧
    result [⟨a,some 51⟩,⟨{b with uid:=52},some 81⟩]=none ∧
    result [⟨a,none⟩]=none ∧ result [⟨a,some 82⟩]=none ∧
    result [] file=none ∧ result [] joint fst=none ∧
    result [] joint {snd with credit:={snd.credit with order:=51}}=none ∧
    result [] joint {snd with invoice:=fst.invoice}=none := by
  repeat' first | apply And.intro | rfl
def other (t : Moment) : Row := ⟨{a with uid:=400,time:=t},some 81⟩
theorem across :
    result [⟨a,some 51⟩,other ⟨7,1⟩]=none ∧
    result [⟨a,some 51⟩,other ⟨7,2⟩]=some (2,2) ∧
    result [other ⟨7,2⟩,⟨a,some 51⟩]=none ∧
    result [⟨a,some 51⟩,other fst.credit.booked]=none ∧
    result [⟨a,some 51⟩,other fst.wire.ordered]=none ∧
    result [⟨a,some 51⟩,other ⟨9,1⟩]=some (2,2) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Price.Pair.Tests
