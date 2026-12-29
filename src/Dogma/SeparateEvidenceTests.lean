import Dogma.SeparateEvidenceLedger
import Dogma.SeparateActsTests
set_option maxHeartbeats 9600000
set_option maxRecDepth 16000
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
open Offset Several
open Several.ExtraSource (Sheet sites applySheet original Prepared Settled)

namespace Trials
open Instant.Test (bank finite item)
open Several.Tests (debts first second)
open SeparateActs.Tests (one two three make capped)
def series (cl : Clause) (n := 1) (p := Evidence.unknown) : Study :=
  let b := {bank 1 with order:={(bank 1).order with permit:=p}}
  let f := debts second {item 1 (finite first) with bank:=b} n
  {acts:={file:=f,clause:=fun k => if k=8 then cl else .each,opening:=fun _ => 100}}

def numbers (i : Study) :=
  (outcomes .uncovered i).map fun r =>
    [r.gate,r.cash,r.net,r.left,r.available,r.limits.block.lo,r.limits.block.hi]

def once := series .single
def repeated := series .each
def impossible : Study := {repeated with together:=fun _ => false}
def dispute (p : Evidence) : Study :=
  {acts:=make {a:={SeparateActs.Tests.capped with otherRight:=p},events:=[one],residual:=60}}
def actual : Study := {acts:=make {events:=[one,two,three],residual:=0}}

theorem repeat3659 :
    numbers repeated=[[100,0,0,100,100,0,0],[100,0,0,100,100,0,0]] ∧
    numbers once=[[100,0,0,100,97,3,3],[100,0,0,100,98,2,2]] ∧
    ExtraSource.ask .uncovered repeated.evidence=some .yes ∧
    examine .uncovered repeated.acts=none ∧
    ask .uncovered repeated=some .no ∧ ask .exhaust repeated=some .no ∧
    ask .complete repeated=some .no ∧ ask .uncovered once=some .yes ∧
    ask .uncovered (series .single 3)=some .unknown ∧
    ask .uncovered (series .single 4)=some .no ∧
    ask .uncovered (series (.aggregate 40) 3)=some .unknown ∧
    ask .exhaust once=some .no ∧ ask .complete once=some .yes := by
  repeat' first | apply And.intro | rfl

theorem precise :
    possible .uncovered once 1=some false ∧ possible .uncovered once 2=some true ∧
    possible .uncovered once 3=some true ∧ possible .uncovered once 4=some false ∧
    possible .uncovered repeated 0=some true ∧ possible .uncovered repeated 1=some false ∧
    ask .uncovered impossible=some .conflict ∧
    ask .uncovered (series .each 1 .conflict)=some .conflict ∧
    numbers actual=[[100,0,100,0,0,0,0]] ∧ ask .uncovered actual=some .no := by
  repeat' first | apply And.intro | rfl

theorem refuseGap :
    numbers (dispute .yes)=[[100,0,40,60,60,0,0]] ∧
    ask .uncovered (dispute .yes)=some .no ∧ ask .uncovered (dispute .no)=none ∧
    (table .uncovered (dispute .unknown)).length=2 ∧
    numbers (dispute .unknown)=[[100,0,40,60,60,0,0]] ∧
    ask .uncovered (dispute .unknown)=none ∧ possible .uncovered (dispute .unknown) 0=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Secondary.Means.Instant.SeparateActs.EvidenceBook
