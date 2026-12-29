import Dogma.WireShares
import Dogma.WireExactTests

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
namespace Dogma.Plural.HolderCoincidence.Exact.Shares.Examples
open Active External External.Schedule Exact.Trials
open HolderCoincidence.Tests (five seven)
open Active.Trials (wire)
open External.Schedule.Expense (duty)

def split11 : ShareBack.Fraction.Cash.Statement :=
  ⟨⟨11,2⟩,[11],⟨11,2⟩,⟨11,2⟩⟩
def other := series 11 [five,wire 32 21 7 10 2 11,Exact.Trials.third]
def outsider := series 11 [five,wire 32 21 7 10 2 99,Exact.Trials.third]
def special : ShareBack.Contract.Deed := ⟨duty fixed.r,10,⟨10,1⟩,.price [(11,8),(10,6)]⟩
def signed := {fixed with r:={fixed.r with signatures:=Expense.Tests.sign special [10,11]}}

theorem eleven :
    Exact.read disputed = none ∧
    Exact.recourse disputed 11 = none ∧
    paid disputed (rows disputed.r) = [5,6,0] ∧
    paid disputed switched = [4,7,0] ∧
    result disputed = .one split11 ∧
    result (series 11 switched) = .one split11 ∧
    allocation disputed = some split11 ∧
    recourse disputed 11 = some ⟨11,2⟩ ∧
    (recourse disputed 11).bind Ratio.integer = none ∧
    recourse disputed 10 = none ∧ recourse disputed 13 = none ∧
    (recourse fixed 11).bind Ratio.integer = some 7 ∧
    recourse fixed 11 = Exact.recourse fixed 11 := by
  repeat' first | apply And.intro | rfl

theorem limits :
    allocation {disputed with timing:=.unresolved} = none ∧
    allocation {disputed with r:={disputed.r with expense:=.unknown}} = none ∧
    allocation {disputed with r:={disputed.r with expense:=.no}} = none ∧
    allocation {disputed with r:={disputed.r with full:=.unknown}} = none ∧
    allocation (series 16) = none ∧
    allocation (series 11 [five,seven,{Exact.Trials.third with uid:=31}]) = none ∧
    allocation other = none ∧ allocation outsider = none ∧
    allocation signed = none ∧
    Exact.assignment signed ≠ none := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Plural.HolderCoincidence.Exact.Shares.Examples
