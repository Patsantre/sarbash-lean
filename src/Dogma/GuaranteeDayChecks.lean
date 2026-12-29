import Dogma.GuaranteeMaturityTests
import Dogma.GuaranteeInactionTests
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6100000
namespace Dogma.Guarantee.Pause.Maturity.DayChecks
open Maturity.Trial (x run)
def y := {x with copy:=Maturity.Trial.sent {Call.prescribed with lastOrdinal:=some 2} 18,release:=some ⟨18,2⟩}
def r (d i : Nat) := run y ⟨d,i⟩ .extinguished
def bought (i : Key) := {x with paid:=[Ledger.money i 14 2 8 32]}
def post (n : Nat) := {x with start:=⟨n,1⟩,duration:=1,paid:=[]}
theorem controls :
    r 18 1=some (100,.wait) ∧ r 18 2=some (100,.pay 100) ∧
    r 18 3=some (100,.pay 100) ∧ r 19 0=some (100,.ceased) ∧
    run (bought 8) ⟨19,0⟩=none ∧ run (bought 9) ⟨19,0⟩=some (68,.pay 68) ∧
    run (post 16) ⟨17,3⟩=some (100,.wait) ∧ run (post 17) ⟨18,3⟩=none ∧
    run {x with start:=⟨45,1⟩,paid:=[]} ⟨47,1⟩=none ∧
    Inaction.Trial.run {y with signs:=[]}=Inaction.Trial.yes := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Maturity.DayChecks
