import Dogma.InterestKnown
import Dogma.InterestClosingTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
namespace Dogma.Overdue.Period.Closing.Tests
open Period.Tests (hold x ordinary cutoff)
def laterPay := {Overdue.Trials.remittance 5 5 1 10000 with uid:=41}
def earlierPay := {laterPay with uid:=40,time:=⟨5,0⟩}
def report (d : Nat) (xs : List (Item Delivery)) :=
  {hold with book:={hold.book with complete:=d,payments:=xs},throughDay:=4,asOf:=⟨5,2⟩}
theorem recorded :
    find (report 4 [laterPay])=some laterPay ∧
    status (report 4 [laterPay])=.uncertain ∧
    status (report 4 [earlierPay,laterPay])=.uncertain ∧
    status (report 5 [laterPay])=.closed laterPay ∧
    status (report 5 [earlierPay,laterPay])=.closed earlierPay ∧
    status (report 4 [])=.uncertain ∧ status (report 5 [])=.openDebt ∧
    status (report 5 [laterPay,earlierPay])=.invalid ∧
    status (report 4 [x,second,finalPay])=.closed finalPay ∧
    status (report 4 [x,second,finalPay,laterPay])=.closed finalPay ∧
    ordinary (report 4 [laterPay]) cutoff=some 200 ∧
    ordinary (report 4 [earlierPay,laterPay]) cutoff=some 200 := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Closing.Tests
