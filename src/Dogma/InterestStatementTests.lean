import Dogma.InterestStatement
import Dogma.InterestKnownTests
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7200000
namespace Dogma.Overdue.Period.Closing.Statement.Tests
open Closing.Tests (report laterPay second finalPay)
open Period.Tests (x ordinary)
def bank := report 4 [x,second,finalPay]
def longer := {bank with throughDay:=5}
def lacking := {longer with fact:={longer.fact with first:=none,decision:=x.uid}}
def statement (c : Case) := read (ofCase c)
theorem independentCheck :
    status bank=.closed finalPay ∧ status longer=.invalid ∧ ready longer=false ∧
    ordinary longer=none ∧ statement bank=.closed finalPay ∧
    statement longer=.closed finalPay ∧ statement lacking=.closed finalPay ∧
    statement (report 4 [laterPay])=.uncertain ∧
    statement (report 5 [laterPay])=.closed laterPay ∧
    statement (report 5 [x,second])=.openDebt ∧
    statement (report 5 [second,x])=.invalid ∧ statement (report 4 [])=.uncertain ∧
    statement {longer with asOf:=⟨4,16⟩}=.openDebt := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Closing.Statement.Tests
