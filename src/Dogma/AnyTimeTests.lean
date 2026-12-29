import Dogma.AnyTimeReasons
import Dogma.AnyTimeReward
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Priority.AnyTime.Tests
open Reward

def cut : Moment := ⟨16,0⟩
def promise : Item Rescue.Promise := ⟨11,91,⟨1,1⟩,⟨4,18,⟨1,1⟩,70⟩⟩
def find : Rescue.Finding := ⟨5,18,⟨3,0⟩⟩
def debt : Bond := ⟨11,91,11,.unilateral,4,5,.doAct,.money 1,70⟩
def missing : Check := ⟨debt,.time,51,.missing⟩
def place : Check := ⟨debt,.place,51,.excluded⟩
def statute : Check := ⟨debt,.time,54,.resolved ⟨9,3⟩⟩
def file : Rescue.File := ⟨91,some promise,some find,none,none,cut⟩
def letter : Item DemandTime.Call := ⟨12,91,⟨3,1⟩,⟨11,5,4,some ⟨5,1⟩⟩⟩
def next : Item DemandTime.Call := ⟨13,91,⟨4,1⟩,⟨11,5,4,some ⟨7,1⟩⟩⟩
def gap : Search := ⟨debt,cut,true,.yes,false,[missing,place]⟩
def base : Case := ⟨file,gap,[letter,next]⟩

theorem reward :
    Rescue.reward file=some debt ∧ check base=some (debt,.general ⟨314,0⟩) ∧
    inspect base .presentation=some (debt,[10]) ∧ inspect base .receipt=some (debt,[12]) ∧
    inspect {base with calls:=[next,letter]} .receipt=none ∧
    inspect {base with calls:=[{letter with time:=⟨3,0⟩}]} .presentation=none ∧
    inspect {base with calls:=[{letter with uid:=11}]} .presentation=none ∧
    inspect {base with calls:=[{letter with deal:=90}]} .presentation=some (debt,[]) ∧
    inspect {base with calls:=[{letter with what:={letter.what with byWhom:=6}}]} .presentation=
      some (debt,[]) ∧
    inspect {base with facts:={file with discovered:=none}} .receipt=none ∧
    inspect {base with facts:={file with discovered:=some {find with found:=⟨1,0⟩}}} .receipt=none ∧
    inspect {base with facts:={file with discovered:=some {find with finder:=6}}} .receipt=none := by
  repeat' first | apply And.intro | rfl

def resolved (f : Finding) := consult debt cut {gap with notes:=[{missing with finding:=f}]}
def via (d : Bond) := consult debt cut {gap with notes:=[place,{statute with debt:=d}]}
def dissent := Finding.competing ⟨9,3⟩ ⟨7,2⟩
def rule := Answer.general ⟨314,0⟩

theorem distinctions :
    via debt=.prior [statute] ∧ via {debt with deal:=92}=rule ∧
    via {debt with basis:=.injury}=rule ∧ via {debt with creditor:=6}=rule ∧
    resolved .missing=rule ∧
    resolved .unknown=.prior [{missing with finding:=.unknown}] ∧
    resolved .excluded=.prior [{missing with finding:=.excluded}] ∧
    resolved dissent=.prior [{missing with finding:=dissent}] ∧
    consult debt cut {gap with notes:=[],completeness:=.unknown}=.incomplete .unknown ∧
    consult debt cut {gap with notes:=[],completeness:=.conflict}=.incomplete .conflict ∧
    consult debt cut {gap with needed:=false}=.unnecessary ∧
    consult debt cut {gap with incompatible:=true}=.incompatibleNature ∧
    consult debt ⟨15,0⟩ gap=.anotherFile ∧
    inspect {base with rules:={gap with notes:=[statute]}} .receipt=none := by
  repeat' first | apply And.intro | rfl

theorem witnessed (g : Ground) :
    let b := {debt with basis:=g}
    ∃ q, consult b cut q=rule ∧
      ∃ c ∈ q.notes, c.debt=b ∧ c.issue=.time ∧ c.finding=.missing := by
  let b := {debt with basis:=g}
  let c := {missing with debt:=b}
  refine ⟨{gap with debt:=b,notes:=[c]},?_,c,List.Mem.head _,rfl,rfl,rfl⟩
  rw [rule,consult_iff]
  simp [Gap,gap,c,missing,b]

end Dogma.Priority.AnyTime.Tests
