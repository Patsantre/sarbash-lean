import Dogma.JournalPlanChoices
import Dogma.SinglePlanFailure
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
namespace Dogma.Repeat.Slice.Resolution.Next.Check
open Life Life.Ledger Revision Integrated Comparison Common Series Series.Dates
open Pair.Trials Series.Tests Resolution.Checks
def alien : Resolution.Request := {three with atDays:={three.atDays with
   offers:=[⟨⟨17,.excess,.refund⟩,1⟩]}}
def several := plan twoCosts (agenda [4,5] .each)

theorem reachesSeven :
    Public.singlePlan alien = .error .outsideCosts ∧
    Public.singlePlan (plan doubled (agenda [4,5] .each)) = .error .journal ∧
    Public.singlePlan (plan twoCosts (agenda [4,4])) = .error .series ∧
    Public.singlePlan (plan moved (agenda [5])) = .error .noTable ∧
    Public.singlePlan {three with method:=.specified 1 1} = .error .noAllocation ∧
    (∃ e, Public.singlePlan {three with atDays:={three.atDays with first:=2}} = .error (.evenings e)) ∧
    Public.singlePlan {several with uniform:=some .refund} = .error .noCommon ∧
    (Public.singlePlan several).toOption.isSome = true ∧
    (Public.singlePlan (two true .refund)).toOption.isSome = true ∧
    Public.journalPlan (two true .refund) = .error .incompatible := by
  repeat' first | apply And.intro | apply Exists.intro | rfl

theorem actualRejections :
    Public.tryRepayment (two true .refund) ⟨2,[finalWire]⟩ = .error (.earlier .incompatible) ∧
    Public.tryRepayment installment ⟨2,[again]⟩ = .error .entries ∧
    Public.tryRepayment installment ⟨2,[cash 6 4 .repeatRegress 2]⟩ = .error .entries ∧
    (∃ e, Public.tryRepayment installment ⟨2,[cash 6 4 .refund 3]⟩ = .error (.later e)) ∧
    (Public.tryRepayment installment ⟨2,[finalWire]⟩).toOption.isSome = true := by
  repeat' first | apply And.intro | apply Exists.intro | rfl
end Dogma.Repeat.Slice.Resolution.Next.Check
