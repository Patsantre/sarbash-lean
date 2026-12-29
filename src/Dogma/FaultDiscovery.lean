import Dogma.FaultFirstTests
set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance.DiscoveryTests
open Fault.Trials (day fire)
open Chance.Tests (trade personalCase transfer run)
def saw := day 4
def early := Moment.mk 3 1
def close := Moment.mk 3 2
def process (wrongful limit : Moment) :=
  {trade with facts:={trade.facts with close:=some limit,wrongful:=⟨wrongful,.yes⟩}}
def known (w : Moment) :=
  {trade with facts:={trade.facts with grade:=some (w,.simple),review:=⟨⟨early,.no⟩,⟨early,.no⟩⟩}}
def earlyCare :=
  {personalCase with facts:={personalCase.facts with review:=⟨⟨early,.yes⟩,⟨early,.yes⟩⟩}}

theorem lateEnough (u v x t r) (h : review u v x t=some r) :
    (∀ d,x.facts.close=some d → ¬d.earlier x.facts.breach.event=true) ∧
    (∀ d g,x.facts.grade=some (d,g) → ¬d.earlier x.facts.breach.event=true) ∧
    (x.facts.wrongful.fact≠.unknown → ¬x.facts.wrongful.atTime.earlier x.facts.breach.event=true) := by
  obtain ⟨⟨a,b,c⟩,_⟩ := consistent u v x t r h
  have notBefore (d : Moment) (m : x.facts.breach.event.through d=true) :
      ¬d.earlier x.facts.breach.event=true := by
    simp only [Moment.through_iff,Moment.before_iff] at m ⊢
    omega
  exact ⟨fun d h => notBefore d (a d h),fun d g h => notBefore d (b (d,g) h),
    fun k => notBefore _ (c.resolve_left k)⟩

theorem contrast :
    run (process early close) 6=none ∧ run (process early saw) 6=none ∧
    run (process saw close) 6=none ∧ run (process saw saw) 6=some (.risk,40,9,some 9) ∧
    run (known early) 6=none ∧ run (known saw) 6=some (.culpable,40,9,some 9) ∧
    run earlyCare 6=some (.diligent,40,9,none) := by
  repeat' first | apply And.intro | rfl

def pay (d : Moment) :=
  run {trade with due:=d,journal:=[transfer 5 7 99,transfer 6 8 4],facts:={trade.facts with events:=[{fire 5 with start:=close,stop:=some ⟨3,3⟩}]}} 6
theorem bounds :
    pay early=some (.risk,1,5,some 5) ∧ pay close=some (.force,1,5,none) ∧
    pay ⟨3,3⟩=some (.risk,1,5,some 5) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Chance.DiscoveryTests
