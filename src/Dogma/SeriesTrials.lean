import Dogma.SeriesPublic
import Dogma.PairTrials
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Dogma.Repeat.Common.Series.Tests
open Dogma.Pilot Life Life.Ledger Mixed Revision Integrated Pair.Trials Comparison
def three := history 3 (owing ++ [tick 6 (.paid 4 1 2 1),tick 7 (.paid 1 4 2 1),
  tick 8 (.paid 2 4 2 1),tick 9 (.paid 1 4 2 1)]) [⟨7,4,.refund⟩,⟨8,5,.repeatRegress⟩,⟨9,6,.refund⟩]
def headTail := {route with second:={route.second with source:=6},unit:=.together}
def agenda (is : List Nat) (u := Pair.Unit.together) : File :=
  ⟨3,.absent,is.map (fun j => ⟨j,.yes,false⟩),route.plan,u⟩
def read (i : Integrated.Request) (f : File) :=
  (Public.series i strict f).toOption.map fun a => a.map fun z =>
    z.readings.map fun r => (r.course.map origin, r.course.map (fun e => e.row.result), r.available)
def onePaid := history 2 (owing ++ [tick 6 (.paid 2 4 2 1)]) [⟨6,4,.repeatRegress⟩]
def onlyOne := {agenda [4,5] with
  costs:=[⟨4,.yes,false⟩,⟨5,.no,false⟩]
  plan:={route.plan with notice:=cause}}
def tooMuch := history 1 [tick 4 (.paid 4 1 2 1),tick 5 (.paid 4 1 2 1)] []
def endOnly := history 3 [tick 4 (.paid 4 1 2 1),tick 5 (.paid 4 1 2 1),tick 6 (.paid 4 1 2 1)] []

theorem threeKinds :
    conclusion three headTail=some [(.refund,.refund)] ∧
    read three (agenda [4,6])=some (.error (.need [4,5,6])) ∧
    read three (agenda [4,4,6])=some (.error (.need [4,5,6])) ∧
    read three (agenda [4,6,5])=some (.error (.need [4,5,6])) ∧
    read three (agenda [4,5,6])=some (.ok []) ∧
    read three (agenda [4,5,6] .each)=some (.ok [([4,5,6],[.refund,.due 2 1 1 1,.refund],[])]) ∧
    read endOnly (agenda [4,5,6])=some (.ok [([4,5,6],[.unchosen,.unchosen,.unchosen],
      [.refund,.repeatRegress])]) := by
  repeat' first | apply And.intro | rfl

theorem noPromise :
    read onePaid onlyOne=some (.ok [([4,5],[.due 2 1 1 1,.unchosen],[])]) ∧
    read onePaid {onlyOne with costs:=(agenda [4,5]).costs}=
      some (.ok [([4,5],[.due 2 1 1 1,.unchosen],[.repeatRegress])]) ∧
    read (learn true false) (agenda [4,5] .each)=some (.ok []) ∧
    read twoDirect (agenda [4,5])=some (.ok [([4,5],[.refund,.refund],[.refund])]) ∧
    read (back 5 7 1) (agenda [4,5] .each)=some (.ok [([4,5],[.refund,.due 2 1 1 0],[])]) ∧
    read tooMuch (agenda [4])=some (.error (.need [4,5])) ∧
    read tooMuch (agenda [4,5])=some (.error (.unreadable 5 .notRepeat)) ∧
    read (history 1 [] []) (agenda [])=some (.error .empty) := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Common.Series.Tests
