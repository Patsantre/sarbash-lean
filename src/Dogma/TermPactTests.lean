import Dogma.TermPact
import Dogma.PromiseTriangleTests
set_option autoImplicit false
namespace Dogma.Personal.Period.TermPact.Tests
open Days
def form := Promise.Triangle.Tests.limited
def pay := Backing.Schedule.Tests.price 10
def lender (x : Option Nat) : Copy := ⟨form.beneficiary,x⟩
def giver (x : Option Nat) : Copy := ⟨form.giver,x⟩
def run (h g : Option Nat) (v := Gap.statutory) :=
  read v (cal false) (jan.serial+49) feb pay (lender h) (giver g)
def own := some (jan.serial+550)
theorem contrast :
    run none none=.byLaw (jan.serial+424) ∧ run none none .necessary=.noContract ∧
    run none none .unlimited=.indefinite ∧ run own own=.agreed (jan.serial+550) ∧
    run own none=.disagreement ∧ run none own=.disagreement ∧
    run own (some (jan.serial+551))=.disagreement ∧
    read .statutory (cal true) (jan.serial+49) feb pay (lender none) (giver none)
      =.byLaw (jan.serial+425) ∧
    read .statutory (cal false) (jan.serial+48) feb pay (lender none) (giver none)
      =.unchecked ∧
    read .statutory (cal false) (jan.serial+49) feb pay (lender none)
      ⟨{form.giver with who:=7},none⟩=.disagreement := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Period.TermPact.Tests
