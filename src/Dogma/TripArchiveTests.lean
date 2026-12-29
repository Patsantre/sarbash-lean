import Dogma.TripArchive
import Dogma.TripExpenseTests
set_option autoImplicit false
namespace Dogma.Venue.Increase.Travel.Tests
open Journey.Tests (old)
open Increase.Tests (six endDay)
def alt := trip 47 ⟨9,0⟩
def one := paper old
def two := paper alt
def paid (ds : List Record) (x : Journey.Trip) := audit ds 53 endDay x [six]
def laterPage := {two with account:={two.account with time:=⟨11,1⟩}}

theorem common :
    paid [one] old=some 4 ∧ paid [two] alt=some 4 ∧
    paid [one,one] old=some 4 ∧ paid [one,two] old=none ∧
    paid [two,one] old=none ∧ paid [two,one] alt=none ∧
    paid [laterPage,one] old=some 4 ∧ audit [laterPage,one] 53 ⟨11,1⟩ old [six]=none ∧
    audit [one,one] 53 endDay old [six,six]=none ∧
    audit [one] 54 endDay old [six]=none ∧
    paid [one,paper (trip 42 ⟨8,8⟩)] old=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Increase.Travel.Tests
