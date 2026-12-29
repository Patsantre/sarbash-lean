import Dogma.PromiseLossSize
import Dogma.PromiseDeliveredTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace Dogma.Personal.Promise.Natural

theorem openQuestion (c f t xs a k z)
    (ok : read c f t xs a k none=some z) (other : Nonmoney f) :
    (z.usual=.known none ↔ ∀ q, recover c (damage f k q) t=none) ∧
    (z.usual=.unknown ↔ recover c (damage f k 0) t=none ∧
       ∀ q, 0<q → ∃ r, recover c (damage f k q) t=some r) := by
  have test : z.usual=unpriced c f t k := by
    rw [((read_iff ..).mp ok).2.2.1]
    cases d : f.debt.object <;> simp [ordinary,d] <;> exact False.elim (other _ d)
  rw [test]
  exact ⟨impossible_iff ..,sensitivity ..⟩

namespace Check
open Window

def other := {tested with guaranty:={tested.guaranty with debtor:=48}}
def ended := {tested with guaranty:={tested.guaranty with activeOn:=fun day => decide (day≤2)}}
def under (x : Nat) :=
  {tested with guaranty:={tested.guaranty with totalPaymentLimit:=some 3},spent:=x}
def zero := some (1,Amount.known none,(none : Option (Object × Nat)))
def risk (c : Cover) := construction [] none either c

theorem excluded :
    risk other=zero ∧ construction [] (some 40) either other=zero ∧
    risk ended=zero ∧ risk (under 3)=zero ∧
    risk (under 2)=some (1,.unknown,none) ∧
    construction [] (some 0) either (under 2)=zero ∧
    construction [] (some 1) either (under 2)=some (1,bill 1,none) ∧
    construction [] (some 40) either (under 2)=some (1,bill 1,none) ∧
    risk tested=some (1,.unknown,some (.work 9,1)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Dogma.Personal.Promise.Natural
