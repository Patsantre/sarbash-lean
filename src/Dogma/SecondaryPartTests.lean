import Dogma.SecondaryPartSame
import Dogma.SecondaryOppositionTests
set_option autoImplicit false
set_option maxHeartbeats 8300000
namespace Dogma.Secondary.Triangle.PartCall.Tests
open Triangle.Tests (full priorForty claim money cash paidMain sure)
open Opposition.Tests (charge old)
open Notice.Tests (prompt notified without)
open Means.Instant.Test (item noOther)

def sixtyTwo : Payment := {Triangle.Tests.full with x:=claim (item 0 noOther) 62,actual:=money 62}
def later (n : Nat) := {sixtyTwo with before:=[paidMain n]}
def check (p : Payment) (n : Nat) (a := without) :=
  assess .paid p a (charge p n) old
def supported (n : Nat) (k : Nat) :=
  chosen .paid (later 40) without (charge (later 40) n) old k

theorem partialDemand :
    Opposition.ask .paid sixtyTwo without (charge sixtyTwo 62) old=none ∧
    check sixtyTwo 62=some ⟨⟨62,62⟩,.yes,.yes⟩ ∧
    check sixtyTwo 62 notified=some ⟨⟨62,62⟩,.yes,.no⟩ ∧
    check sixtyTwo 62 {prompt with joins:=[],suit:=some ⟨51,17,⟨8,0⟩,sixtyTwo.x.demand⟩}=check sixtyTwo 62 ∧
    check {Triangle.Tests.full with actual:=money 62} 62=check sixtyTwo 62 ∧
    check {sixtyTwo with actual:=money 80} 62=check sixtyTwo 62 ∧
    check sixtyTwo 63=none ∧ size sixtyTwo 63=some .no ∧
    check {sixtyTwo with actual:=money 10} 10=some ⟨⟨10,10⟩,.yes,.yes⟩ ∧
    check {priorForty with before:=[paidMain 24]} 36=some ⟨⟨36,36⟩,.yes,.yes⟩ ∧
    range sure=none ∧ range {sixtyTwo with complete:=.unknown}=none ∧
    range {sixtyTwo with actual:=cash 42 4 62 9 5}=none := by
  repeat' first | apply And.intro | rfl

theorem overlap :
    check (later 40) 22=some ⟨⟨22,60⟩,.yes,.yes⟩ ∧
    check (later 40) 23=some ⟨⟨22,60⟩,.unknown,.yes⟩ ∧
    check (later 40) 60=some ⟨⟨22,60⟩,.unknown,.yes⟩ ∧
    check (later 40) 60 notified=some ⟨⟨22,60⟩,.unknown,.no⟩ ∧
    check (later 40) 61=none ∧ size (later 40) 61=some .no ∧
    supported 22 22=some (title (later 40) 22,.yes) ∧ supported 22 21=none ∧
    supported 23 22=none ∧ supported 23 23=some (title (later 40) 23,.yes) ∧
    supported 23 44=some (title (later 40) 44,.yes) ∧
    supported 60 60=some (title (later 40) 60,.yes) ∧ supported 60 61=none ∧
    range (later 62)=some ⟨0,38⟩ ∧ range (later 100)=some ⟨0,0⟩ ∧
    range (later 101)=some ⟨0,0⟩ ∧ size (later 101) 1=some .no ∧
    check {later 40 with actual:=money 10} 10=some ⟨⟨10,10⟩,.yes,.yes⟩ ∧
    check {later 40 with actual:=money 33} 23=some ⟨⟨22,33⟩,.unknown,.yes⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Triangle.PartCall.Tests
