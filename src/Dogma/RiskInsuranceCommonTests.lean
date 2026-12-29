import Dogma.RiskInsuranceCommon
import Dogma.RiskInsuranceTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Indemnify.Increase.Insurance.Common.Tests
open Insurance.Tests (x doubt file)
def first := {x with amount:=1,caused:=1,omitted:=.unknown}
def second := {doubt with amount:=2,caused:=2}
def action (k : Key) (xs : List Part) : Action :=
  ⟨k,x.measure,true,true,.deliberate,xs⟩
def same (xs : List Part) := decideOn file [action 40 xs]
def separate (k : Key) := decideOn file [action 40 [first],action k [second]]

theorem oneChoice :
    same [first,second]=[(0,3),(3,0)] ∧
    separate 41=amounts file [first,second] ∧
    separate 41=[(0,3),(2,1),(1,2),(3,0)] ∧
    separate 40=[] ∧ same [{first with omitted:=.yes},second]=[(3,0)] ∧
    same [{first with omitted:=.no},second]=[(0,3)] ∧
    same [{first with omitted:=.yes},{second with omitted:=.no}]=[] ∧
    same [first,{second with accessible:=false}]=[] ∧
    same [first,{second with degree:=.simple}]=[] ∧
    same [first,{second with measure:=⟨5,1⟩}]=[] ∧
    same [first,{second with item:=first.item}]=[] ∧
    decideOn file [action 40 [first],action 41 [{second with item:=first.item}]]=[] ∧
    same [first,{second with actor:=1}]=[] := by decide
end Dogma.Indemnify.Increase.Insurance.Common.Tests
