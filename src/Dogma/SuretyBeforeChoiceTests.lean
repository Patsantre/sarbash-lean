import Dogma.SuretyBeforeChoice
import Dogma.SuretyQualityTests
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 10000000
namespace Dogma.Personal.SuretyQuality.BeforeChoice.Check
open SuretyQuality.Tests
def three := {two with units:=below 6 :: below 7 :: below 8 :: List.replicate 4 good}
def silent := {two with units:=(List.replicate 2 (⟨9,none⟩:UnitTest)) ++ List.replicate 5 good,choice:=none}
theorem repairs : pay standard three 2=some (bill 2) ∧ pay standard three 3=none ∧
    pay (day 6 1) three 3=some (bill 3) ∧ pay (day 6 1) three 4=none ∧
    pay (day 7 1) three 4=some (bill 4) ∧ pay (day 8 1) three 5=some (bill 5) ∧
    linked standard silent=false ∧ pay standard silent 3=none ∧
    priceClaim standard silent .quantityOnly priceCover 5=none := by
  repeat' first | apply And.intro | rfl
theorem twoTerms :
    usable standard silent=true ∧
    price standard silent .untilFixed priceCover 3=some (bill 3) ∧
    price standard silent .untilFixed priceCover 4=none ∧
    price standard silent .quantityOnly priceCover 5=some (bill 5) ∧
    price standard silent .quantityOnly priceCover 6=none ∧
    usable standard {two with choice:=none}=false ∧
    usable standard {silent with units:=good::silent.units}=false ∧
    correction standard silent=none ∧ correction standard two=some (notice,2) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.SuretyQuality.BeforeChoice.Check
