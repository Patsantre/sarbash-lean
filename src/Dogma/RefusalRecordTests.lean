import Dogma.InitiateDemandTests
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.DefaultTime.Initiative.Tests
open DemandTime

def reported (n id : Nat) (t : Moment) : Block :=
  let e := {offered with act:={offered.act with uid:=id,what:={offered.act.what with units:=n}}}
  {missing with response:=.refusal e true,fromTime:=t}
def good := reported 60 10 ⟨5,3⟩
def bad := reported 59 10 ⟨5,3⟩
def other := {missing with fromTime:=⟨6,4⟩,response:=.refusal {offered with act:={offered.act with uid:=11,time:=⟨6,3⟩,what:={offered.act.what with units:=59}}} true}

def packet (xs : List Block) (d:=9) := {f with c:={f.c with blocked:=xs,cut:=⟨d,5⟩}}
def test (xs : List Block) (d:=9) :=
  let r := packet xs d
  (strictAt r notice good,
    (shield .still .presentation r notice good (fun _ => 0) ⟨5,0⟩ ⟨40,100⟩ ⟨11,0⟩).isSome)

theorem different :
    test [good]=(true,true) ∧ test [good,good]=(true,true) ∧
    test [good,bad]=(false,false) ∧ test [bad,good]=(false,false) ∧
    test [good,{bad with cured:=some ⟨6,1⟩}]=(false,false) ∧
    test [good,{good with cured:=some ⟨6,1⟩}]=(false,false) ∧
    test [good,{good with key:=9}]=(false,false) ∧
    test [good,{bad with fromTime:=⟨8,1⟩}] 7=(true,true) ∧
    test [good,{bad with fromTime:=⟨8,1⟩}] 8=(false,false) ∧
    test [good,other]=(true,true) ∧
    test [good,reported 59 11 ⟨6,4⟩]=(false,false) ∧
    test [good,reported 60 10 ⟨6,4⟩]=(true,true) ∧
    initiative .still (packet [good,bad])=some true ∧
    strictAt (packet [missing,bad,good]) notice missing=false := by
  repeat' first | apply And.intro | rfl
end Dogma.DefaultTime.Initiative.Tests
