import Dogma.CreditSafeguardTests


set_option autoImplicit false
namespace Dogma.CreditSafeguard.Tests

def difference (n : Nat) :=
  (evaluate {standard with file:={standard.file with funds:=n}} early).map
    fun z => (z.securityLoss,z.loss,z.restricted)

theorem border :
    difference 14 = some (15,1,true) ∧
    difference 15 = some (15,0,false) := by
  exact ⟨rfl,rfl⟩

end Dogma.CreditSafeguard.Tests
