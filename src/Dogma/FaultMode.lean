import Dogma.FaultDiscovery
set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance.ModeTests
open Trials (day fire)
open Chance.Tests (personalCase trade own obstacle run)
def event (x : Case) (n : Nat) :=
  {x with due:=day n,facts:={x.facts with events:=[fire 5]}}

theorem contrast :
    event trade 3=obstacle ∧
    run (event trade 1) 6=some (.risk,40,9,some 9) ∧
    run (event personalCase 1) 6=some (.diligent,40,9,none) ∧
    run (event trade 3) 6=some (.force,40,9,none) ∧
    run (event personalCase 3) 6=some (.force,40,9,none) ∧
    run (event own 1) 6 .status=some (.risk,40,9,some 9) ∧
    run (event own 1) 6 .business=some (.diligent,40,9,none) ∧
    run (event own 3) 6 .status=run (event own 3) 6 .business ∧
    run (event trade 1) 5=some (.pending,40,9,none) ∧
    run (event trade 1) 7=some (.risk,0,9,some 9) ∧
    run (event personalCase 1) 7=some (.diligent,0,9,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Chance.ModeTests
