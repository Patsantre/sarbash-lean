import Dogma.AssignmentBoundProof
import Dogma.AssignmentCaseTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Examples
open Forms (day statement initial wire)
open Trials (opening)
def missing := opening none
def receipt : Receipt := ⟨initial.b,wire 10,.yes,day 4⟩
def rem (x : Docket) (d : Receipt) (n := statement 39) :=
  (applyBy x d n).map fun r =>
    (r.2.cash,r.1.prior.b.units,r.2.left,r.2.counter,r.2.net)

theorem payment :
    possible missing=.error .noBirth ∧ act missing (statement 39)=.error .noBirth ∧
    possibleBy missing receipt=.yes ∧ rem missing receipt=some (10,30,21,11,39) ∧
    rem missing receipt (statement 39 20)=none ∧
    rem missing receipt (statement 40)=some (10,30,20,10,40) := by
  repeat' first | apply And.intro | rfl

theorem anyEarlier (a : Moment) (r : a.through (day 3)=true) :
    ∃ s z, Permitted (opening (some a)) (statement 39) s z ∧ z.net=39 := by
  have k : rem missing receipt=some (10,30,21,11,39) := payment.2.2.2.1
  obtain ⟨⟨s,z⟩,g,b⟩ := Option.map_eq_some'.mp k
  exact ⟨s,z,((apply_iff ..).mp g).2 a r,(Prod.mk.inj (Prod.mk.inj
    (Prod.mk.inj (Prod.mk.inj b).2).2).2).2⟩

theorem notProof :
    possibleBy missing {receipt with allocated:=.unknown}=.unknown ∧
    rem missing {receipt with allocated:=.no}=none ∧
    rem missing {receipt with title:={receipt.title with key:=8}}=none ∧
    rem missing {receipt with wire:=wire 10 30}=none ∧
    rem missing {receipt with seen:=day 2}=none ∧
    rem missing {receipt with seen:=⟨20,1⟩}=none ∧
    rem missing {receipt with seen:=day 20}=some (10,30,21,11,39) ∧
    rem (opening (some ⟨3,1⟩)) receipt=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Examples
