import Dogma.BankPurportFormTests
set_option autoImplicit false
namespace Dogma.Guarantee.BankPurport.Form
open BankPurport.Tests (paid pay loan)
def onPaper (n : Nat) := evaluate .paper .presume (Trial.via .paper) (paid n)
def onWire (n : Nat) := evaluate .electronic .presume Trial.wire (paid n)
theorem oneMore :
    onWire 40=some (80,80) ∧ onWire 41=some (80,79) ∧ onWire 42=some (80,78) ∧
    onPaper 40=some (80,80) ∧ onPaper 41=some (80,79) ∧ onPaper 42=some (80,78) ∧
    evaluate .electronic .presume {Trial.wire with creditor:=.no} (paid 41)=none ∧
    evaluate .electronic .presume Trial.wire {loan with cash:=[pay 41,pay 41]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.BankPurport.Form
