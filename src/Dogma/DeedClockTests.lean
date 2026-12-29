import Dogma.DeedClock
import Dogma.DeedRecordTests

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 7900000
namespace Dogma.Cession.Bargains.Deed.Clock.Tests
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime
open Cases (give take addTo four eight query entry doneAt)

def day (n : Nat) : Stamp := ⟨n,0⟩
def once := [give (day 3),take (day 5)]
def renewed := once ++ [give (day 7)]
def file (xs : List Mark) := addTo xs (.separateAct 22)
def report (xs : List Mark) (v : Separate.RuleAtSigning) (n := 8) := do
  let z ← evaluate (file xs) {query .book v with cut:=day n}
  let p ← z.consideration
  return (z.signed,z.deed,z.pos.stage,z.pos.holder,z.pos.original,z.pos.assigned,
    z.pos.instrument,p.received)
def moved (t n : Nat) :=
  some (four,some (day t),Future.Stage.identified .existing (day t),some 6,0,100,
    some Instrument.bilateralAct,n)
def waiting (n : Nat) : Option (Stamp × Option Stamp × Future.Stage × Option Person ×
    Nat × Nat × Option Instrument × Nat) :=
  some (four,none,.awaitingTransfer,some 3,100,0,some .waitingForAct,n)

theorem split :
    entry (file renewed) (query .book .last) .condition = doneAt (day 7) (day 5) ∧
    report renewed .last 4 = waiting 0 ∧ report renewed .each 4 = waiting 0 ∧
    report renewed .last 5 = moved 5 29 ∧ report renewed .each 5 = waiting 29 ∧
    report renewed .last 8 = moved 5 70 ∧ report renewed .each 8 = moved 7 70 ∧
    report once .last 8 = moved 5 70 ∧ report once .each 8 = waiting 70 := by
  repeat' first | apply And.intro | rfl

theorem sameText :
    report [give four,take (day 5)] .last = moved 5 70 ∧
    report [give four,take (day 5)] .each = moved 5 70 ∧
    report [give four,{take (day 5) with version:=2}] .last = waiting 70 ∧
    report [give four,{take (day 5) with document:=23}] .last = waiting 70 ∧
    report [give four,{take (day 5) with byParty:=7}] .each = waiting 70 ∧
    report [give four,{take (day 5) with purpose:=.convey 8}] .each = waiting 70 ∧
    report [give (day 2),take (day 3)] .last = waiting 70 ∧
    entry (addTo [give eight,take eight]) (query .book) .confirms = doneAt four eight ∧
    evaluate (addTo [give eight,take eight]) (query .book) = none := by
  repeat' first | apply And.intro | rfl

theorem formBoundary (b : Sale) (v : Formality.FileFacts Key Person)
    (h : b.actForm 7 = some v) : evaluate b (query .book .last) = none := by
  cases e : evaluate b (query .book .last) with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,_,_,u,_⟩ := (evaluate_iff ..).mp e
    have k : b.actForm 7 = none := u.2.2.2.2.1 rfl
    rw [h] at k
    contradiction

end Dogma.Cession.Bargains.Deed.Clock.Tests
