import Dogma.SellerObstacle
import Dogma.RefusedClearTests
set_option autoImplicit false
namespace Dogma.Deposit.Price.Obstacle.Tests
open Redress.Delay
open Dogma.Deposit.Trials
open Dogma.Deposit.Price.Tests

def day := schedule (offer false) ⟨6,3⟩
def later := {r with original:={r.original with due:=moment}}

theorem atCut :
    openAt day 99 ⟨5,0⟩=true ∧ lateDebt day 99 ⟨5,0⟩=false ∧
    creditor day 99 ⟨5,0⟩=true ∧ lateDebt day 0 ⟨6,2⟩=false ∧
    lateDebt day 0 ⟨6,3⟩=true ∧
    left r none [] ⟨5,0⟩=some 100 ∧ condition .sameEffect r none [] ⟨5,0⟩ true=some false ∧
    left (direct true) none [] ⟨5,0⟩=some 0 ∧
    condition .direct (direct true) none [] ⟨5,0⟩ true=some true ∧
    condition .direct (direct true) none [] ⟨5,0⟩ false=some false ∧
    left r (some d) [] moment=some 0 ∧
    condition .sameEffect r (some d) [] moment true=some false ∧
    condition .direct r (some d) [] moment true=some false ∧
    left later (some d) [] moment=some 0 ∧
    condition .sameEffect later (some d) [] moment true=some true ∧
    condition .direct later (some d) [] moment true=some false ∧
    left later (some d) back one=some 100 ∧
    condition .sameEffect later (some d) back one true=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Price.Obstacle.Tests
