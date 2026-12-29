import Dogma.PartialShieldTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3100000
namespace Dogma.Personal.Alert.AfterPayment.PartialShield.Tests



def meetAt := money 21 41 other
def missOne := money 22 42 other
def reserve (q : Point) := {invoked q with notice:=none}

theorem oneCoin :
    totals base (joint meetAt)=[(39,39,19)] ∧
    totals base (joint missOne)=[(40,40,18)] ∧
    totals base ⟨invoked twenty,[reserve meetAt]⟩=[(39,20,38)] ∧
    totals base ⟨reserve twenty,[reserve meetAt]⟩=[(39,0,58)] ∧
    totals base ⟨reserve twenty,[invoked meetAt]⟩=[(39,20,38)] ∧
    totals base ⟨{invoked twenty with substantiated:=false},[invoked meetAt]⟩=
      [(39,20,38)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.AfterPayment.PartialShield.Tests
