import Dogma.OffsetExpiry
import Dogma.OffsetBuilderTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Against.Trials
open Passive
def ended : Option Moment := some ⟨3,0⟩
def demandCase (s : Speaker) (last : Option Moment) :=
  {work 1200 s with price:={price 1200 with expiry:=last}}

def ruling (s : Speaker) (priceEnd loanEnd : Option Moment)
    (es : List Step := []) (u := Offset.Prescription.author) (v := View.receipt) :=
  (hired.assess u v loanEnd (demandCase s priceEnd) cut es).map
    fun a => (a.book.due,a.counter,a.used,a.cash)
theorem reversal :
    ruling .lender ended none=some (0,0,1200,0) ∧
    ruling .lender ended none [] .both=some (1200,1200,0,0) ∧
    ruling .borrower ended none=some (1200,1200,0,0) ∧
    ruling .borrower none ended=some (0,0,1200,0) ∧
    ruling .lender none ended=some (1200,1200,0,0) ∧
    ruling .borrower ended ended=some (1200,1200,0,0) ∧
    ruling .lender ended ended=some (1200,1200,0,0) ∧
    ruling .borrower none none=some (0,0,1200,0) ∧
    ruling .lender none none=some (0,0,1200,0) ∧
    ruling .lender ended none [priorFee 400]=some (400,0,800,0) ∧
    ruling .borrower ended none [priorFee 400]=some (1200,800,0,0) ∧
    ruling .lender ended none ShareBack.Trials.paid=some (0,1200,0,1200) ∧
    ruling .lender ended none [priorFee 1200]=some (1200,0,0,0) ∧
    ruling .borrower (some ⟨3,2⟩) none=some (1200,1200,0,0) ∧
    ruling .borrower (some ⟨3,2⟩) none [] .author .dispatch=some (0,0,1200,0) ∧
    ruling .borrower (some cut) none=some (0,0,1200,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Against.Trials
