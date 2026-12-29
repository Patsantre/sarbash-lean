import Dogma.ImmediateFlowTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common

namespace Samples
open Pilot Check
def unresolved (o : Option Bool) :=
  let i := Pair.Trials.history 2 [Comparison.tick 4 (.paid 4 1 2 2)] []
  let f := i.base.facts
  let g := {f with grounds:=fun n => (f.grounds n).map fun e =>
      {e with data:={e.data with refund:=o}}}
  {i with base:={i.base with facts:=g}}
def same (o : Option Bool) :=
  let i := unresolved o
  let s := at80
  (compareReadings i Check.request s .delivery).toOption.map fun r =>
      r.2.2.map fun p => (p.linkedRefund,p.linkedRegress)

def verdicts (o : Option Bool) :=
  focus (unresolved o) at80 (requestOf .delivery .both .filing1239 .paymentsOnly)
def neither := (true,([] : List Path),[(4,false,false,Outcome.unchosen)])
def options := (true,[Path.refund,Path.repeatRegress],[(4,true,true,Outcome.unchosen)])

theorem uncertainty :
    same none=some [(.excluded,.excluded),(.shown,.shown)] ∧
    same (some false)=some [(.excluded,.excluded)] ∧
    same (some true)=some [(.shown,.shown)] ∧
    verdicts none=some [neither,options] ∧
    verdicts (some false)=some [neither] ∧
    verdicts (some true)=some [options] ∧
    actualAt (unresolved none) at80 (requestOf .delivery)=
      some [(some [([],[],0,0,0,false)],2)] := by
  repeat' first | apply And.intro | rfl

end Samples
end Dogma.Repeat.Immediate.SeriesLink
