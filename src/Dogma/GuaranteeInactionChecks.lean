import Dogma.GuaranteeInactionTests
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6500000
namespace Dogma.Guarantee.Pause.Inaction.Checks
open Trial (e f x t)
def expense := {e with time:=⟨17,2⟩,what:={e.what with full:=27,credit:=3}}
def d (i : Nat) := {x with start:=⟨i,1⟩,duration:=2}
def a (i : Nat) := {Trial.pause with began:=⟨i,1⟩,days:=2}
def b (i : Nat) := {x with paid:=[Ledger.money i 13 1 8 1]}
def bothAt (i : Nat) := both (b i) Trial.pause t e f
theorem dates :
    recorded (d 17) (a 17)=true ∧ taken (d 17) (a 17)=false ∧
    observed (d 17) (a 17) t expense=none ∧
    observed (d 16) (a 16) t expense=some [1,1,24] ∧
    (Reliance.copy x.copy).text.reviewDays=none ∧
    Maturity.distinct (b 8) t=false ∧ bothAt 8=some (none,none) ∧
    bothAt 10=some (none,none) ∧
    bothAt 13=some (none,some [1,2,8]) ∧
    bothAt 14=some (Trial.yes,none) ∧
    bothAt 15=some (Trial.yes,some [1,2,8]) ∧
    both {x with paid:=[Ledger.money 8 13 1 8 100]} Trial.pause t e f=some (none,none) := by
  repeat' first | apply And.intro | rfl
theorem normal (y : Maturity.File) : (Reliance.copy y.copy).text.reviewDays=none := by rfl
end Dogma.Guarantee.Pause.Inaction.Checks
