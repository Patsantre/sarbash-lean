import Dogma.RiskCompanyVote
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 13500000
namespace Dogma.Indemnify.Ballots.Vote.Tests
open Indemnify.Trials (organisations window vote loss remit day)
open Checks (slip)
def org := {vote with group:=organisations}
def file : File :=
  ⟨org,Trials.event org,window,some (slip 0),loss org 17 40000,[]⟩
def broad (f : File) := issue f .saleOnly .included
def rule (k : Kind) (p : Place) (v : Syntax) (l : Location) :=
  eligible v l {organisations with kind:=k,place:=p}
def path (es) := broad {file with payments:=es}
def outside := {file with agreement:={org with group:={organisations with place:=.standalone}}}
def individual := {file with agreement:=vote}
theorem difference :
    issue file .both .included=.outside ∧ broad file=.owed 32000 0 32000 0 ∧
    issue individual .both .included=.owed 32000 0 32000 0 ∧
    broad individual=.owed 32000 0 32000 0 ∧
    broad {file with ballot:=none}=.unresolved ∧
    broad {file with ballot:=some (slip 1)}=.expected ∧
    broad {file with ballot:=some {slip 0 with choice:=⟨6,2,0⟩}}=.unresolved ∧
    broad outside=.outside ∧ issue outside .saleOnly .equivalent=.owed 32000 0 32000 0 ∧
    rule .shares .clause .both .included=false ∧ rule .shares .clause .saleOnly .included=false ∧
    rule .participation .clause .both .included=false ∧
    rule .participation .clause .saleOnly .included=false := by
  repeat' first | apply And.intro | rfl

theorem received :
    path [remit 3 32000]=.owed 32000 0 32000 0 ∧
    path [remit 2 20000]=.owed 32000 20000 12000 0 ∧
    path [remit 2 34000]=.owed 32000 34000 0 2000 ∧
    path [{remit 2 1 with time:=day 6}]=.invalid ∧
    path [{remit 2 1 with time:=day 17}]=.owed 32000 0 32000 0 ∧
    path [remit 2 1,remit 2 1]=.invalid := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Ballots.Vote.Tests
