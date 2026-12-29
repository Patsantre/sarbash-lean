import Dogma.InterestStatementTests
set_option autoImplicit false
namespace Dogma.Overdue.Period.Closing.Statement.Roles
open Overdue.Trials (debt remittance)
def full := remittance 5 4 17 10000
def trial (b : Bond) (e : Item Delivery) := read ⟨b,[e],4,⟨4,17⟩⟩
theorem participants :
    trial debt full=.closed full ∧
    trial {debt with creditor:=4} (remittance 4 4 17 10000)=.invalid ∧
    trial {debt with object:=.thing 9} {full with what:={full.what with object:=.thing 9}}=.invalid ∧
    trial {debt with conduct:=.abstain} full=.invalid ∧
    trial debt {full with what:={full.what with object:=.money 8}}=.openDebt ∧
    trial debt (remittance 4 4 17 10000)=.openDebt ∧
    trial debt (remittance 5 4 17 9999)=.openDebt ∧
    trial debt (remittance 5 4 18 10000)=.openDebt ∧
    trial debt {full with what:={full.what with giver:=3}}=.openDebt := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Closing.Statement.Roles
