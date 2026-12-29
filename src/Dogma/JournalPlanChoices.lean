import Dogma.JournalPlanReasons
import Dogma.SeriesExtensionTrials
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 25000000
namespace Dogma.Repeat.Slice.Resolution.Next.Check
open Life Life.Ledger Revision Integrated Comparison Common Series Series.Dates
open Pair.Trials Series.Tests Resolution.Checks

def choice (q : Resolution.Request) := (Public.journalPlan q).toOption.map fun r =>
  (r.way,r.schedules.length,r.schedules.map fun t =>
    t.map fun d => (d.1,d.2.course.map (fun e => (origin e,e.history.actual.paid))))

theorem noPaymentYet :
    choice (one 1 (some .repeatRegress) .repeatRegress)=
      some (.repeatRegress,1,[[(1,[(4,0)])]]) ∧
    choice (one 1 none .refund)=some (.refund,1,[[(1,[(4,0)])]]) ∧
    choice (one 1 none .repeatRegress)=some (.repeatRegress,1,[[(1,[(4,0)])]]) ∧
    choice rest=some (.refund,1,[[(1,[(4,1)])]]) := by
  repeat' first | apply And.intro | rfl

theorem exclusions :
    Public.journalPlan {half with uniform:=none}=.error .noUniform ∧
    Public.journalPlan {half with uniform:=some .suretyRight}=.error .unsupported ∧
    Public.journalPlan (one 1 (some .repeatRegress) .refund)=.error .incompatible ∧
    choices (two true .refund)=some (1,1) ∧
    choices (two true .repeatRegress)=some (1,1) ∧
    Public.journalPlan (two true .refund)=.error .incompatible ∧
    Public.journalPlan (two true .repeatRegress)=.error .incompatible := by
  repeat' first | apply And.intro | rfl

def three := one 3 none .refund
def installment := appended three ⟨1,[direct]⟩
def finalWire := cash 6 4 .refund 2
def again := {finalWire with id:=5}

theorem installments :
    choice three=some (.refund,1,[[(1,[(4,0)])]]) ∧
    choice installment=some (.refund,1,[[(1,[(4,1)])]]) ∧
    outcome installment ⟨2,[finalWire]⟩=some [[(1,[(4,1,2)]),(2,[(4,3,0)])]] ∧
    (Public.tryRepayment installment ⟨2,[again]⟩).toOption=none ∧
    (Public.tryRepayment installment ⟨2,[cash 6 4 .repeatRegress 2]⟩).toOption=none ∧
    (Public.tryRepayment installment ⟨2,[cash 6 4 .refund 3]⟩).toOption=none ∧
    (Public.tryRepayment three ⟨1,[finalWire,direct]⟩).toOption=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Slice.Resolution.Next.Check
