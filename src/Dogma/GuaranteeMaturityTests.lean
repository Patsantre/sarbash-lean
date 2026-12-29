import Dogma.GuaranteeMaturity
import Dogma.GuaranteeRelianceTests
import Dogma.GuaranteePauseFileTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.Pause.Maturity.Trial
def sent (p : Call.Rule) (last : Nat) :=
  Reliance.Trial.make {Reliance.Trial.sent with filing:=p,text:={bank with last:=last}}
def part := Ledger.money 17 19 1 8 40
def rest := Ledger.money 18 19 2 8 60
def x : File := ⟨sent Call.prescribed 18,100,Call.amended,11,[Review.old,Unified.eight],
  [part,rest],⟨11,3⟩,7,none,[Docket.Example.event]⟩
def run (f : File) (t : Moment) (w := Effect.submitted) (v := EndView.actual) := answer f v w t
def a : Moment := ⟨19,0⟩
def b : Moment := ⟨19,1⟩
def c : Moment := ⟨19,2⟩
theorem edge :
    run x ⟨18,9⟩ .extinguished=some (100,.wait) ∧
    run x a=some (100,.pay 100) ∧ run x a .extinguished=some (100,.ceased) ∧
    run x b=some (60,.pay 60) ∧ run x b .extinguished=some (60,.ceased) ∧
    run x c=some (0,.paid) ∧ run {x with paid:=[part,part]} b=none ∧
    run {x with paid:=[{part with what:={part.what with beneficiary:=4}}]} b=some (100,.pay 100) ∧
    run {x with release:=some ⟨15,3⟩} ⟨15,3⟩ .extinguished=some (100,.pay 100) ∧
    run {x with release:=some ⟨15,3⟩} ⟨15,3⟩ .extinguished .scheduled=some (100,.wait) := by
  repeat' first | apply And.intro | rfl

def byPost := {x with copy:=sent Call.prescribed 10}
def onArrival := {x with copy:=sent {Call.prescribed with deadline:=.receipt} 10}
def atLimit (pos : Nat) :=
  let f := {Call.amended with main:={Call.amended.main with delivery:=.received ⟨10,pos⟩}}
  {x with copy:=sent {Call.prescribed with deadline:=.receipt,lastOrdinal:=some 2} 10,request:=f}

theorem arrival :
    run byPost a=some (100,.pay 100) ∧ run byPost a .extinguished=some (100,.ceased) ∧
    run onArrival a=none ∧ run (atLimit 2) a=some (100,.pay 100) ∧
    run (atLimit 3) a=none ∧ run {x with copy:={x.copy with signed:=byPost.copy.signed}} a=none ∧
    run {x with signs:=[]} a=none ∧ run {x with duration:=8} a=none ∧
    run {x with stamps:=[Review.old]} a=none ∧ run {x with linked:=12} a=none ∧
    run {x with paid:=[Ledger.money 11 11 2 8 100]} a=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Maturity.Trial
