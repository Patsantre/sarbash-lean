import Dogma.InterestBench
import Dogma.InterestObligationTests
import Dogma.InterestWindowTests
set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 30000
namespace Dogma.Overdue.Review.Bench.Tests
open Compound.Pair.Tests (file)
open Overdue.Trials (rate)
open Period.Tests (prices change)
def term : Special := ⟨.agreement,file.debt,3,4,3,.yes,730000⟩
def item := rate 7 3 4 4 365000
def source : Source := ⟨file,44,.missing,365,change (prices [item]) term⟩
def event : Injury.Selection.Event := ⟨file.debt,44,⟨3,0⟩,.missing⟩
def motion : Application := ⟨event,⟨4,6⟩,4,⟨5,0⟩⟩
def act (n : Nat) : Review := ⟨event,⟨4,6⟩,⟨5,2⟩,some motion,true,n⟩
def result (m : Review) (q := source) (f := Floor.unresolved) (t := Moment.mk 5 4) :=
  (check q t m f).map (·.judgment)
def missing := {source with papers:=change (prices [{item with lo:=4}]) term}
def late := {source with papers:={source.papers with
  place:={source.papers.place with known:=⟨5,3⟩}}}


def tenth := {source with papers:=change (prices [{item with rate:=36500}]) {term with rate:=73000}}
theorem scale :
    check tenth ⟨5,4⟩ (act 21) .unresolved=[⟨true,4,some (2,2),.invalid⟩] ∧
    result (act 2) tenth=[.award 2] ∧ result (act 1) tenth=[.below 2] := by
  repeat' first | apply And.intro | rfl

theorem twoMinima :
    check source ⟨5,4⟩ (act 21) .unresolved=[⟨true,44,some (20,21),.award 21⟩] ∧
    result (act 19)=[.belowBoth 20 21] ∧ result (act 20)=[.pending] ∧
    result (act 20) source .simple=[.award 20] ∧
    result (act 20) source .keepMethod=[.below 21] ∧
    result (act 44)=[.award 44] ∧ result (act 45)=[.invalid] ∧
    result (act 21) missing=[.pending] ∧ result (act 44) missing=[.award 44] ∧
    result (act 21) late=[.pending] ∧
    result (act 21) source .unresolved ⟨5,1⟩=[.award 44] := by
  repeat' first | apply And.intro | rfl

theorem strict :
    result {act 21 with manifest:=false}=[.invalid] ∧
    result {act 21 with motion:=none}=[.invalid] ∧
    result {act 21 with motion:=some {motion with applicant:=5}}=[.invalid] ∧
    result {act 21 with motion:=some {motion with untilDate:=⟨4,5⟩}}=[.invalid] ∧
    result {act 21 with event:={event with id:=43}}=[.invalid] ∧
    result {act 21 with motion:=some {motion with filed:=⟨5,3⟩}}=[.invalid] ∧
    result (act 21) {source with papers:=change (prices [item]) {term with source:=.law}}=[] ∧
    result (act 21) {source with papers:=change (prices [item]) {term with debt:={file.debt with creditor:=7}}}=[] ∧
    result (act 21) {source with papers:=change (prices [{item with currency:=8}]) term}=
      [.pending] ∧
    result (act 21) {source with papers:=change (prices [item,{item with rate:=0}]) term}=
      [.pending] ∧
    result (act 21) {source with path:={file with payments:=[Compound.Pair.Tests.remit 1]}}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Review.Bench.Tests
