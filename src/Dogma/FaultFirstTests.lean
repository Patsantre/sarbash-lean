import Dogma.FaultFirst
import Dogma.FaultChanceTests
set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance.Beginning.Tests
open Chance.Tests (obstacle trade run)
open Fault.Trials (day fire)

def whenDue (d : Moment) (e : Event) :=
  {trade with due:=d,facts:={trade.facts with events:=[e]}}
def expires := {fire 5 with start:=day 2,stop:=some ⟨3,4⟩}
def after := {fire 5 with start:=⟨3,1⟩}
def seenLate := {fire 5 with extraordinary:=⟨day 7,.yes⟩}

theorem boundary :
    run {obstacle with due:=day 1} 6=some (.risk,40,9,some 9) ∧
    run {obstacle with due:=⟨3,3⟩} 6=some (.force,40,9,none) ∧
    run obstacle 6=some (.force,40,9,none) ∧
    run (whenDue (day 3) after) 6=some (.risk,40,9,some 9) ∧
    run (whenDue ⟨3,3⟩ expires) 6=some (.force,40,9,none) ∧
    run (whenDue ⟨3,4⟩ expires) 6=some (.risk,40,9,some 9) ∧
    run (whenDue (day 3) seenLate) 7=some (.risk,0,9,some 9) ∧
    run (whenDue (day 4) (fire 5)) 6=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Chance.Beginning.Tests
