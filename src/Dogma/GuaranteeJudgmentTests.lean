import Dogma.GuaranteeJudgment
import Dogma.GuaranteeDefaultTests
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
namespace Dogma.Guarantee.Ceiling.Delay.Court.Trial
open Delay.Trial (x t title suit quote)
def p := Ledger.money 13 16 2 8 20
def q := Ledger.money 14 17 3 8 30
def u := Ledger.money 15 18 2 8 24
def y := {x with paid:=[p,q,u]}
def act := {title with suit:={suit with amount:=80},awarded:=80}
def a : Moment := ⟨20,9⟩
def b : Moment := ⟨21,4⟩
def next (z := y) (s := Survival.preserved) (w := act) := after z .different b w s
theorem single :
    protect y .different ⟨17,2⟩=some {suit with amount:=80} ∧
    enforce y .different act.enforceable act=some (50,50) ∧
    enforce y .different t act=some (26,26) ∧
    quote y=some (26,some (78,some 82,some 160)) ∧
    enforce y .different a act=some (26,26) ∧ enforce y .different b act=none ∧
    enforce y .different t title=none ∧ sum (payments y t)=74 := by
  repeat' first | apply And.intro | rfl
theorem two :
    next y=some (26,26) ∧ next y .endsWithDocument=some (26,0) ∧
    next {y with paid:=[p,q,u,Ledger.money 16 21 1 8 9]}=some (17,17) ∧
    next {y with paid:=[p,q,u,Ledger.money 16 21 1 8 26]}=some (0,0) ∧
    next {y with paid:=[p,q,u,Ledger.money 16 21 1 8 27]}=none ∧
    next {y with paid:=[p,q,u,Ledger.money 15 21 1 8 9]}=none ∧
    next y .preserved {act with inForce:=.unknown}=none ∧
    next y .preserved {act with enforceable:=⟨21,0⟩}=none ∧
    next y .preserved {act with suit:={act.suit with respondent:=1}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Ceiling.Delay.Court.Trial
