import Dogma.GuaranteeNeighbor
import Dogma.GuaranteeDateChecks
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Dogma.Guarantee.Pause.Scrutiny.Neighbor.Trial
open Scrutiny.Trial (wrong a b)
def nine := {Call.amended with main:={Call.amended.main with demand:=9}}
def other := {Review.old with demand:=9}
def extra := {Unified.eight with demand:=9}
def e (i n : Nat) := Ledger.money 99 17 1 i n
def x (es : Ledger.History) : Case :=
  ⟨{wrong with paid:=es,release:=some ⟨17,3⟩},[nine],[other,extra]⟩
def f := x [e 9 1]
def run (y : Case) (u := Closure.discovered) := report y .annex ⟨17,2⟩ b a .actual u
theorem transfer :
    Scrutiny.Trial.review ⟨17,2⟩ .discovered f.source=false ∧
    run f=some (99,true) ∧ run f .forfeited=some (99,false) ∧
    run (x [e 8 1])=none ∧ run (x [e 8 0])=some (100,true) ∧
    run (x [e 9 100])=some (0,true) ∧ run (x [e 9 101])=none ∧
    run (x [e 9 1,Ledger.money 100 17 2 9 49])=some (50,true) ∧
    run (x [e 9 1,Ledger.money 100 17 2 8 49])=none ∧
    run (x [e 9 1,e 9 1])=none := by
  repeat' first | apply And.intro | rfl

theorem origin :
    run {f with others:=[]}=none ∧ run {f with others:=[nine,nine]}=none ∧
    run {f with others:=[nine,Call.amended]}=none ∧
    run {f with stamps:=[other]}=none ∧
    run {f with stamps:=[other,Unified.eight]}=none ∧
    run (x [Ledger.money 99 11 0 9 1])=none ∧
    run (x [Ledger.money 99 11 3 9 1])=some (99,true) ∧
    run (x [Ledger.money 9 17 1 9 1])=none ∧
    run (x [Ledger.money 8 17 1 9 1])=none ∧
    run (x [{e 9 1 with what:={(e 9 1).what with beneficiary:=2}}])=some (100,true) ∧
    run (x [Ledger.money 99 17 4 9 2])=some (100,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Scrutiny.Neighbor.Trial
