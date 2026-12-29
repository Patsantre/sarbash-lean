import Dogma.RiskEvidence
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 26000
namespace Dogma.Indemnify.Dossier.Tests
open Indemnify.Trials (day commercial court event loss window embargo expense ban)
def main : Bond := ⟨4,31,10,.agreement,1,2,.doAct,.thing 99,100⟩
def report (a : Agreement) (f : Fact) : Report := ⟨31,12,a.target,day 5,day 7,f⟩
def check (a : Agreement) (f : Fact) (b := main) :=
  offer .both .included window a b (Trials.event a) (report a f) [loss a 39 10000] .occurrence
def permit (v : Evidence) := Fact.prohibition 40 4 v
def impossible := {embargo with risk:=.impossibility}

theorem test :
    check embargo (permit .no)=some 60000 ∧ check embargo (permit .unknown)=some 60000 ∧
    check impossible (permit .no)=some 0 ∧ check impossible (permit .yes)=some 60000 ∧
    check impossible (permit .unknown)=none ∧ check impossible (permit .conflict)=none ∧
    check impossible (.cannot 4 .yes)=some 60000 ∧ check impossible (.cannot 8 .yes)=some 0 ∧
    check {embargo with risk:=.other 77} (.external 77)=some 60000 ∧
    check {embargo with risk:=.other 77} (.external 76)=some 0 ∧
    check {embargo with ownValid:=false} (permit .yes)=some 0 ∧
    check embargo (permit .yes) {main with creditor:=3}=none ∧
    check embargo (permit .yes) {main with creditor:=1,debtor:=2}=some 60000 ∧
    check embargo (permit .yes) {main with key:=7}=none ∧
    offer .both .included window embargo main {ban with causedByBreach:=true}
      (report embargo (permit .yes)) [expense] .occurrence=some 0 := by
  repeat' first | apply And.intro | rfl

def named (x : Person) := {court with group:=commercial,risk:=.suit x,subject:=.own 17}
theorem targets :
    check (named 9) (.demand 9 .authority 3)=some 8000 ∧
    check (named 9) (.demand 9 .privatePerson 3)=some 8000 ∧
    check (named 9) (.demand 9 .authority 2)=some 0 ∧
    check {named 9 with target:=2} (.demand 9 .authority 2)=some 8000 ∧
    check (named 2) (.demand 2 .privatePerson 3)=some 0 ∧
    check (named 3) (.demand 3 .authority 3)=some 0 ∧
    check (named 9) (.refusal 9 3)=some 0 ∧
    offer .both .included window embargo main ban
      {report embargo (permit .yes) with caseId:=71} [expense] .occurrence=none ∧
    offer .both .included window embargo main ban
      {report embargo (permit .yes) with known:=day 31} [expense] .occurrence=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Dossier.Tests
