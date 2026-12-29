import Dogma.CoactorNoticeAudit
import Dogma.TeamPriorityTests



set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6900000
namespace Dogma.Personal.Team.Book.Account.Priority.Notice.Tests
open Priority.Tests (ask file signedBy)
open Allocation (single)
open Account.Tests (line)

def q := Priority.Tests.all
def alt := Priority.Tests.anyOne
def at4 (p : Nat) : Moment := ⟨4,p⟩
def fFirst := file q [ask 2 1]
def fBoth := file q [ask 2 1,ask 4 2]
def draft3 := ask 3 3 q 1 false

theorem order1139 :
    plan (file q []) (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.all,[[2],[4]],3⟩ ∧
    plan fFirst (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.all,[[4]],3⟩ ∧
    plan (file q [ask 4 2]) (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.all,[[2]],3⟩ ∧
    plan fBoth (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.all,[],3⟩ ∧
    plan (file alt []) (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.any,[[2,4]],3⟩ ∧
    plan (file alt [ask 2 1 alt]) (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.any,[],3⟩ ∧
    quote (file q []) (at4 3) single=some 0 ∧
    quote fFirst (at4 3) single=some 0 ∧
    quote (file q [ask 4 2]) (at4 3) single=some 0 ∧
    quote (file q [ask 4 1,ask 2 2]) (at4 3) single=some 70 ∧
    quote (file alt [ask 2 1 alt]) (at4 3) single=some 70 ∧
    quote (file alt [ask 4 2 alt]) (at4 3) single=some 70 := by
  repeat' first | apply And.intro | rfl



theorem delivered1139 :
    fBoth.steps.all (fun e => e.what.target != 3)=true ∧
    ready fBoth draft3=true ∧ quote fBoth draft3.time single=some 70 ∧
    MayApproach fBoth draft3.time single 70 ∧
    answer fBoth draft3 single=none ∧ (∀ n, ¬ MayDemand fBoth draft3 single n) ∧
    audit fBoth draft3 single=none := by
  exact ⟨rfl,rfl,rfl,⟨by decide,70,rfl,Nat.le_refl _⟩,rfl,fun _ => unhanded rfl,rfl⟩


theorem refute :
    ¬ (∀ (f : File) (d : Letter), MayApproach f d.time single 70 → MayDemand f d single 70) :=
  fun h => delivered1139.2.2.2.2.2.1 70 (h fBoth draft3 delivered1139.2.2.2.1)

theorem boundaries :
    plan (file q []) (at4 0)=none ∧
    quote (file q []) (at4 0) single=none ∧
    quote (file q [ask 2 0,ask 4 2]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 4 4]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 4 3]) (at4 3) single=none ∧
    quote (file q [ask 2 1,ask 4 2 q 1 false]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 4 2 q 6]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 4 2 alt]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,{ask 4 2 with deal:=12}]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 2 2]) (at4 3) single=some 0 ∧
    quote (file q [ask 2 1,ask 9 2]) (at4 3) single=some 0 ∧
    quote (file q [ask 4 2,ask 2 1]) (at4 3) single=none ∧
    quote (file q [ask 2 1,{ask 4 2 with uid:=301}]) (at4 3) single=none := by
  repeat' first | apply And.intro | rfl

theorem signatures :
    plan {fBoth with signs:=[signedBy q 2,signedBy q 3,signedBy q 4]} (at4 3)=none ∧
    plan {fBoth with signs:=[signedBy q 1,signedBy q 2,signedBy alt 3,signedBy q 4]}
      (at4 3)=none ∧
    plan {fBoth with signs:=[signedBy q 1,signedBy q 2,signedBy q 3,
      {signedBy q 4 with time:=at4 0}]} (at4 3)=some ⟨1,11,at4 0,at4 3,[2,4],.all,[],3⟩ ∧
    plan {fBoth with signs:=[signedBy q 1,signedBy q 2,signedBy q 3,
      {signedBy q 4 with time:=at4 1}]} (at4 3)=none ∧
    plan (file {q with front:=[]} []) (at4 3)=none ∧
    plan (file {q with front:=[2,3,4]} []) (at4 3)=none := by
  repeat' first | apply And.intro | rfl


def logged (xs : List Letter) := file q (xs ++ [ask 3 3])
def complete := logged fBoth.steps
def again := file q [ask 3 1,ask 4 2,ask 2 3,ask 3 4]

theorem omissions :
    audit complete (ask 3 3) single=some 70 ∧
    audit (logged [ask 4 2]) (ask 3 3) single=some 0 ∧
    audit (logged [ask 2 1]) (ask 3 3) single=some 0 ∧
    audit fBoth (ask 3 3) single=none ∧
    audit (file q [ask 2 1,ask 4 2,draft3]) draft3 single=none ∧
    audit (logged complete.steps) (ask 3 3) single=none ∧
    audit (logged [ask 2 1,ask 4 3]) (ask 3 3) single=none ∧
    audit (file q [ask 2 1,ask 4 2,ask 3 3 q 9]) (ask 3 3 q 9) single=none ∧
    audit (file q [ask 2 1,ask 4 2,ask 2 3]) (ask 2 3) single=none ∧
    answer fBoth {ask 3 3 with uid:=301} single=none ∧
    answer fBoth {ask 3 3 with uid:=1} single=none ∧
    answer (before complete (at4 3)) (ask 3 3) single=some 70 := by
  repeat' first | apply And.intro | rfl

theorem second1139 :
    audit again (ask 3 1) single=some 0 ∧
    audit again (ask 3 4) single=some 70 ∧
    quote (file q [ask 3 1,ask 4 2]) (at4 4) single=some 0 ∧
    quote {fBoth with bank:=[line 3 2 2 7]} (at4 4) single=some 63 ∧
    quote {fBoth with bank:=[line 3 2 2 7]} (at4 3) single=none ∧
    audit {complete with bank:=[line 3 2 2 7]} (ask 3 3) single=none := by
  repeat' first | apply And.intro | rfl



def settled := file q [ask 2 1,ask 4 2,ask 3 6]
def paidAll := {settled with bank:=[line 3 2 2 10,line 4 3 3 20,line 5 4 4 40]}

theorem chronology :
    observed complete (ask 3 3)=some true ∧
    observed (logged [ask 4 2]) (ask 3 3)=some false ∧
    observed (logged [ask 2 1]) (ask 3 3)=some false ∧
    observed fBoth (ask 3 3)=none ∧
    observed (file q [ask 2 1,ask 4 2,draft3]) draft3=none ∧
    observed (logged complete.steps) (ask 3 3)=none ∧
    observed again (ask 3 1)=some false ∧
    observed again (ask 3 4)=some true ∧
    observed (file alt [ask 4 1 alt,ask 3 3 alt]) (ask 3 3 alt)=some true ∧
    observed (file alt [ask 3 3 alt]) (ask 3 3 alt)=some false ∧
    observed paidAll (ask 3 6)=some true ∧ audit paidAll (ask 3 6) single=some 0 ∧
    observed {complete with route:=.pact} (ask 3 3)=some true ∧
    audit {complete with route:=.pact} (ask 3 3) single=some 0 := by
  repeat' first | apply And.intro | rfl

theorem money :
    quote Priority.Tests.both (at4 5) single=some 70 ∧
    quote Priority.Tests.partialCase (at4 5) single=some 60 ∧
    quote {Priority.Tests.partialCase with route:=.pact} (at4 5) single=some 0 ∧
    quote {Priority.Tests.partialCase with route:=.pact,reply:=.refused,direct:=12}
      (at4 5) single=some 48 ∧
    quote {fBoth with bank:=[line 3 2 2 10,line 4 3 3 20,line 5 4 4 40]}
      (at4 6) single=some 0 ∧
    quote {fBoth with bank:=[line 5 2 2 10]} (at4 4) single=some 70 ∧
    quote {fBoth with bank:=[line 3 2 2 10 false]} (at4 4) single=some 70 := by
  repeat' first | apply And.intro | rfl

def one (n a b : Nat) (r := Mode.all) : Agreement :=
  ⟨⟨⟨loan 7 n,[2,3],76⟩,[⟨2,a⟩,⟨3,b⟩],false,.silent⟩,[2],3,r⟩
def early (v : Agreement) : File :=
  ⟨v,[1,2,3].map (signedBy v),at4 0,[ask 2 1 v],[],.regular,.notRequested,0⟩

theorem named1139 :
    quote (early (one 100 40 60)) (at4 2) single=some 100 ∧
    quote {early (one 100 40 60) with steps:=[]} (at4 2) single=some 0 ∧
    quote {early (one 100 40 60) with steps:=[ask 4 1 (one 100 40 60)]}
      (at4 2) single=some 0 ∧
    quote (early (one 100 40 60 .any)) (at4 2) single=some 100 ∧
    quote {early (one 100 40 60 .any) with steps:=[]} (at4 2) single=some 0 ∧
    quote (early (one 2 1 1)) (at4 2) single=some 2 ∧
    valid (early (one 1 1 0))=true ∧ cleared (early (one 1 1 0)) (at4 2)=true ∧
    plan (early (one 1 1 0)) (at4 2)=none ∧
    quote (early (one 1 1 0)) (at4 2) single=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.Priority.Notice.Tests
