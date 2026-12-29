import Dogma.ProfitAssessment
import Dogma.ProductionAccessTests
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
namespace Dogma.Injury.Preparation.Tests
open Production.Supply.Tests (both material delivered)
open Redress.Fault.Trials (day)
def booking : Action := ⟨21,both.duty,.plant both.job,5,.preparation,day 2,day 4,.yes⟩
def arrange : Action := {booking with uid:=22,kind:=.measure,occurred:=day 1}
def other : Action := {booking with uid:=23,aimed:=.no}
def finding : Note := ⟨booking,day 6,.supports,[1]⟩
def finding2 : Note := ⟨arrange,day 6,.neutral,[2,3]⟩
def f : Case := ⟨both.duty,.plant both.job,both.due,both.seen,[booking,arrange,other],
  .yes,[finding2,finding]⟩

theorem coverage :
    active f=[booking,arrange] ∧ review f=true ∧
    review {f with notes:=[finding]}=false ∧
    review {f with notes:=[finding2]}=false ∧
    review {f with notes:=[finding,finding2,finding]}=false ∧
    review {f with notes:=[finding,{finding2 with reasons:=[]}]}=false ∧
    review {f with notes:=[finding,{finding2 with action:=other}]}=false ∧
    review {f with notes:=[finding,finding2,{finding2 with action:=other}]}=false ∧
    review {f with actions:=[booking,arrange,{other with aimed:=.unknown}]}=false ∧
    review {f with complete:=.unknown}=false ∧
    review {f with actions:=[booking,arrange,booking]}=false ∧
    review {f with notes:=[finding,{finding2 with time:=day 3}]}=false ∧
    review {f with notes:=[finding,{finding2 with time:=⟨7,1⟩}]}=false ∧
    review {f with actions:=f.actions++[{other with aimed:=.unknown,known:=⟨7,1⟩}]}=true := by
  decide

theorem attribution :
    review {f with actions:=f.actions++[{booking with person:=2}]}=true ∧
    review {f with actions:=f.actions++[{booking with project:=.other 11}]}=true ∧
    review {f with actions:=f.actions++[{booking with debt:={f.debt with source:=9}}]}=true ∧
    review {f with actions:=f.actions++[{booking with occurred:=⟨3,1⟩}]}=true ∧
    review {f with actions:=f.actions++[{booking with uid:=24,occurred:=⟨3,0⟩}]}=false ∧
    review {f with actions:=f.actions++[{booking with uid:=24,known:=⟨7,0⟩}]}=false := by
  decide

def added : Situation := ⟨4,2,3,1,2,0⟩
def kept : Situation := ⟨5,2,3,2,3,0⟩
def lost : Situation := ⟨2,2,3,2,3,1⟩
def markets : List Situation := [kept,added,⟨0,2,3,1,3,0⟩,⟨1,2,3,1,3,0⟩,⟨4,1,3,1,2,0⟩]
def report : Sample := ⟨f.debt,f.project,[arrange,booking],day 6,markets⟩

theorem chanceCases :
    stronger f report=some true ∧ chance markets false=⟨1,5⟩ ∧ chance markets true=⟨2,5⟩ ∧
    Estimate.majority (chance markets true)=false ∧
    stronger f {report with worlds:=[kept]}=some false ∧
    stronger f {report with worlds:=[added,lost]}=some false ∧
    stronger f {report with worlds:=[lost]}=some false ∧ profit lost false=1 ∧ profit lost true=0 ∧
    stronger f {report with worlds:=[]}=none ∧
    stronger f {report with bundle:=[booking]}=none ∧
    stronger f {report with bundle:=[arrange,booking,booking]}=none ∧
    stronger f {report with assessed:=day 3}=none ∧
    stronger f {report with project:=.other 11}=none ∧
    stronger f {report with subject:={f.debt with debtor:=9}}=none ∧
    stronger {f with notes:=[finding]} report=none := by
  decide

def emptyFile := {f with actions:=[],notes:=[]}
theorem plant :
    evaluated f both=some ([finding2,finding],some 30) ∧
    evaluated f material=some ([finding2,finding],none) ∧
    evaluated f {both with delivery:=[delivered 12 5 0]}=some ([finding2,finding],none) ∧
    evaluated f {both with delivery:=[delivered 12 5 1]}=some ([finding2,finding],some 30) ∧
    evaluated f {both with job:={both.job with stop:=day 5}}=none ∧
    evaluated f {both with duty:={both.duty with debtor:=12}}=none ∧
    evaluated {f with notes:=[finding2]} both=none ∧
    evaluated emptyFile material=some ([],none) ∧
    stronger emptyFile {report with bundle:=[]}=none := by
  decide
end Dogma.Injury.Preparation.Tests
