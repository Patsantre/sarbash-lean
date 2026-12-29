import Dogma.CessionFutureWindow
import Dogma.FutureCurrentTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Cession.Prospect.Factory.Tests
open Prospect.Trials (group now)
def a := car 126
def b := {other with what:={other.what with claim:=7}}
def xs := [a,b]
def forDeal (n : Deal) := {group with deal:=some n}
def byKey := Choice.byEntry 7 a.time ⟨10,1⟩
def acquireOne (x : Contract) (v := Choice.one) (d := group) (ys := xs) (p := Price.estimate 100) :=
  (acquireIn .future now d ys x p v ⟨11,0⟩ ⟨11,1⟩ true true).map (·.part.acquired.b.units)
def total (ys : List Contract) :=
  (Live.future now group (ys.map bill) ⟨10,0⟩ ⟨11,0⟩ ⟨11,1⟩).map (List.map pair)

theorem amounts :
    acquireOne a .one (forDeal 17)=some 126 ∧ acquireOne b .one (forDeal 18)=some 101 ∧
    acquireOne a .one (forDeal 18)=none ∧ acquireOne a .one group xs (.range 126 126)=some 126 ∧
    acquireOne a=none ∧ acquireOne a .each=some 126 ∧ acquireOne b .each=some 101 ∧
    acquireOne a byKey=none ∧ acquireOne b byKey=none ∧
    acquireOne a byKey (forDeal 17)=some 126 ∧ acquireOne b byKey (forDeal 18)=some 101 ∧
    acquireOne a .each group [b,a]=some 126 ∧ acquireOne b .each group [b,a]=some 101 ∧
    acquireOne a .each group [a,{b with uid:=a.uid}]=none ∧
    acquireOne a .each group [a,{b with deal:=17}]=none ∧
    total xs=some [(17,7),(18,7)] ∧ total [b,a]=some [(18,7),(17,7)] ∧
    total [a,a]=none ∧ total [a,{a with time:=⟨10,1⟩}]=some [(17,7)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.Factory.Tests
