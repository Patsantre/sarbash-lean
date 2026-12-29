import Dogma.ConditionScope

set_option autoImplicit false
namespace Dogma.Conditions.Scope.Trials
open Unilateral

def purchase (days : List (Key × Moment)) (lag := 0) : Clause :=
  ⟨lease,.delivery days,⟨1,0⟩,lag⟩
def accepted (a : Clause) : Book := ⟨a,[(10,a),(20,a)],true⟩
def slot (i : Nat) : Moment := ⟨5,i⟩
def test (a : Clause) (address period : Key) (u : Moment) (m := sent) :=
  choose (accepted a) ⟨a,some address,m⟩ period u
def autumn := purchase [(3,slot 2),(4,⟨7,0⟩)]
def winter := purchase [(5,slot 2),(4,⟨7,0⟩)]
def warning (a : Clause) : Letter := ⟨a,some 3,sent⟩

theorem selected :
    test autumn 3 3 (slot 2)=true ∧
    test autumn 3 4 ⟨7,0⟩=false ∧
    test autumn 4 4 ⟨7,0⟩=true ∧
    test winter 3 3 (slot 2)=false ∧
    test (purchase [(3,slot 1)]) 3 3 (slot 1)=false ∧
    test (purchase [(3,slot 1),(3,slot 2)]) 3 3 (slot 2)=false ∧
    test (purchase [(3,slot 2)] 1) 3 3 (slot 2)=false ∧
    test autumn 3 3 (slot 2) {sent with what:={sent.what with toParty:=21}}=false ∧
    choose (accepted autumn) (warning winter) 3 (slot 2)=false ∧
    choose {accepted autumn with signed:=[(10,autumn),(20,winter)]} (warning autumn) 3 (slot 2)=false ∧
    choose {accepted autumn with adequate:=false} (warning autumn) 3 (slot 2)=false := by
  repeat' first | apply And.intro | rfl

def flat : Clause := ⟨lease,.rent 8,⟨1,0⟩,2⟩
def other := {flat with lag:=1}
def approved := accepted flat
def endNow : Letter := ⟨flat,none,sent⟩
def one : Pair := ⟨flat,8,⟨6,9⟩,20,1⟩
def two : Pair := ⟨flat,8,⟨7,0⟩,50,2⟩
def three : Pair := ⟨flat,8,⟨9,0⟩,30,1⟩
def minor := {two with property:=9}
def apart := {two with terms:=other}
def allPairs := [one,two,three,minor,apart]
def question : Protest := ⟨20,flat,endNow,⟨6,0⟩⟩
def addressed (p : Protest) (b := approved) :=
  assumption b endNow 8 ⟨7,0⟩ p

theorem riskTaken :
    endLease approved endNow 8 ⟨6,9⟩=false ∧
    endLease approved endNow 8 ⟨7,0⟩=true ∧
    endLease approved {endNow with which:=some 3} 8 ⟨7,0⟩=false ∧
    endLease approved {endNow with notice:={sent with deal:=8}} 8 ⟨7,0⟩=false ∧
    remaining approved endNow ⟨6,9⟩ allPairs=allPairs ∧
    remaining approved endNow ⟨7,0⟩ allPairs=[one,minor,apart] ∧
    addressed question=true ∧
    addressed {question with clause:=other}=false ∧
    addressed {question with person:=10}=false ∧
    addressed {question with delivered:=⟨7,1⟩}=false ∧
    addressed question {approved with signed:=[(10,flat),(20,other)]}=false ∧
    addressed question {approved with adequate:=false}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Conditions.Scope.Trials
