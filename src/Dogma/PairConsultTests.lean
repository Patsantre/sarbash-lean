import Dogma.PairConsult
import Dogma.PairTrials
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Consult.Tests
open Revision Integrated Common Pair.Trials

def count (i : Integrated.Request) (f : Pair.Case) :=
  (Public.paired i strict f).map (fun d => d.both.length)

def opposite := {route with first:=route.second,second:=route.first}
def sameWay := {route with unit:=.together}

theorem threeCases :
    count twoCosts route = some 1 ∧ count twoCosts opposite = none ∧
    count twoCosts {route with first:=route.second} = none ∧
    count twoCosts sameWay = some 0 ∧ count twoDirect sameWay = some 1 ∧
    count (learn true false) route = some 0 ∧
    count (learn false false) route = some 1 := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Consult.Tests
