import Dogma.DelayIndexed
import Dogma.PauseIndexedTrials
import Dogma.GuaranteeDefaultTests

set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 32000
namespace Dogma.Guarantee.Ceiling.Delay.Indexed.Tests
open Delay.Trial (t data seal)
open Pause.Indexed.Trial (y mark)

def two := seal {Delay.Trial.x with d:=y.copy.sent,request:=y.request,stamps:=y.stamps,paid:=[]}
def late := {two with paid:=[Ledger.money 88 17 2 8 73]}
def non := {two with chosen:={two.chosen with positive:=false}}
def check (x : Case) := objective x t .different
def period (x : Case) (u := Review.Clock.common) := report x t .different u
theorem clocks :
    Delay.report late t .different .common=none ∧
    period late=some (⟨12,16⟩,true,some 73,73,.delay) ∧
    period late .reviewOnly=some (⟨12,16⟩,true,some 73,73,.noDate) ∧
    period {late with paid:=[Ledger.money 88 16 2 8 73]}=some (⟨12,16⟩,true,some 73,73,.paidInTime) ∧
    check non=some (⟨12,16⟩,73,0) ∧ period non=none ∧
    check {two with request:={two.request with requested:=101}}=none ∧
    check {two with stamps:=[mark 0,mark 2]}=none ∧
    check {two with paid:=[Ledger.money 88 17 2 8 74]}=none ∧
    check {two with paid:=[Ledger.money 88 17 2 9 73]}=none ∧
    check {two with paid:=[Ledger.money 88 11 1 8 73]}=none := by
  repeat' first | apply And.intro | rfl

def allDue := seal {two with request:={two.request with requested:=100}}
def proofFor (k : Nat) := {data with proof:=some {Delay.Trial.loss with loss:={Delay.Trial.loss.loss with units:=k}}}
def suit (x : Case) (k : Nat) := figure x t .different (proofFor k) .broad .absence
theorem full :
    Delay.figure allDue t .different (proofFor 151) .broad .absence=none ∧
    suit allDue 149=some (100,some (150,some 0,some 150)) ∧
    suit allDue 150=some (100,some (150,some 0,some 150)) ∧
    suit allDue 151=some (100,some (150,some 1,some 151)) ∧
    suit {allDue with chosen:=non.chosen} 151=none ∧
    suit {allDue with stamps:=[mark 0,mark 0]} 151=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Ceiling.Delay.Indexed.Tests
