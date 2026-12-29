import Dogma.SeparateCallTerms
import Dogma.MeansJointTests
import Dogma.SeparateActsTests

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000
namespace Dogma.Secondary.Means.Instant.SeparateActs.Call.Cases
open Several
open Called.Tests (seven direct)

def atTen : Moment := ⟨10,5⟩
def first : Facts :=
  let x := Joint.Trial.a Joint.Trial.press
  Test.finite {x with otherBirth:=⟨6,0⟩, opposite:={x.opposite with term:=.on ⟨10,0⟩}}
def second (n : Nat) (due : Moment) : Facts :=
  let x := Joint.Trial.b Joint.Trial.press n
  {x with otherBirth:=⟨7,0⟩, opposite:={x.opposite with term:=.on due}}

def papers (n z : Nat) (due : Moment) : File :=
  let d := {Presentation.send z with time:=atTen}
  let bank := Test.bank 0 atTen
  let r := {Test.item 0 first with bank:={bank with order:={bank.order with permit:=.no}}}
  let b := second n due
  Several.Tests.file r [.net b] [Several.Tests.separate "A" (.net first),
    Several.Tests.separate "B" (.net b),Several.Tests.separate "C" (.bank r.bank)] d

def choice (c : Clause) (n := 57) (z := 1) (due := Moment.mk 10 0) : Input :=
  {file:=papers n z due,clause:=fun k => if k=first.opposite.b.key then c else .each,
    opening:=fun _ => 100}

def amountsAt (i : Input) (v := Means.Reading.uncovered) :=
  (checkAt seven v i).map fun r =>
    [r.gate,r.cash,r.net,r.left,r.available,r.limits.block.lo,r.limits.block.hi]

theorem pair :
    Joint.examine seven .uncovered (choice .each).file = some .yes ∧
    SeparateActs.examine .uncovered (choice .each) = none ∧
    amountsAt (choice .single) = some [100,0,0,100,97,3,3] ∧
    amountsAt (choice .each) = some [100,0,0,100,100,0,0] ∧
    Plan (choice .each) {} 100 ∧ ¬ Plan (choice .single) {} 100 ∧
    verdict seven .uncovered (choice .each) = some .no ∧
    verdict seven .uncovered (choice .single) = some .yes := by
  refine ⟨rfl,rfl,rfl,rfl,(plan_iff ..).mpr (Nat.le_refl _),?_,rfl,rfl⟩
  rw [plan_iff]
  exact (by decide : ¬ 100 ≤ 97)

theorem variants :
    options seven .uncovered (choice .each) first.opposite.b.key
      [.single,.each,.aggregate 40,.aggregate 41] =
      [(.single,some .yes),(.each,some .no),(.aggregate 40,some .yes),(.aggregate 41,none)] ∧
    options seven .uncovered (choice .each) first.opposite.b.key [] = [] ∧
    verdict seven .uncovered (choice .single 57 3) = some .yes ∧
    verdict seven .uncovered (choice .single 57 4) = some .no ∧
    amountsAt (choice .single) .complete = some [100,0,0,100,97,100,100] ∧
    amountsAt (choice .single) .exhaust = some [100,0,0,100,97,0,0] ∧
    amountsAt (choice .each 56) = some [100,0,0,100,99,1,1] ∧
    amountsAt (choice .each 57 1 ⟨10,5⟩) = some [100,0,0,100,100,0,0] ∧
    amountsAt (choice .each 57 1 ⟨10,6⟩) = some [100,0,0,100,43,57,57] := by
  repeat' first | apply And.intro | rfl

theorem stable (w v) :
    checkAt w v (SeparateActs.Tests.make {}) = SeparateActs.run v (SeparateActs.Tests.make {}) ∧
    verdict w v (SeparateActs.Tests.make {}) = SeparateActs.examine v (SeparateActs.Tests.make {}) :=
  fixed w v _ rfl

end Dogma.Secondary.Means.Instant.SeparateActs.Call.Cases
