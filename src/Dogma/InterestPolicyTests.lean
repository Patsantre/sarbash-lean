import Dogma.InterestPolicy
import Dogma.InterestWindowTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
namespace Dogma.Overdue.Period.PolicyTest.Tests
open Overdue.Trials (rate responsible)
open Period.Tests (hold prices selected change)
def term := {hold with throughDay:=3}
def bundle (d c : Nat) := prices [rate 7 3 3 3 d,{rate 7 3 3 3 c with product:=.privateLoan}]
def due (a : Case) (x y k : Nat) := compare .quotation a responsible (bundle x y) 1 (fun _ => 1) k

theorem alternative :
    due term 700 1100 200=some (some 700,some 1300) ∧
    due term 700 1100 0=some (some 700,some 1100) ∧
    due term 700 500 200=some (some 700,some 700) ∧
    due term 700 400 200=some (some 700,some 600) ∧
    due (vary term 0 0 0) 700 1100 200=due (vary term 10000 666 3100) 700 1100 200 ∧
    compare .quotation term responsible (prices [rate 7 3 3 3 700]) 1 (fun _ => 1) 200=
      some (some 700,none) ∧
    compare .quotation term responsible (change (bundle 700 1100) selected) 1 (fun _ => 1) 200=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.PolicyTest.Tests
