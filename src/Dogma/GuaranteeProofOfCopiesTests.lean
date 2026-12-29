import Dogma.GuaranteeProofOfCopies
import Dogma.GuaranteeCopiesTests
import Dogma.GuaranteePauseFileTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
namespace Dogma.Guarantee.Cost.Audit.NumberedTests
open Cost.Trials (e usual coveredByBank)
open Tests (stamp note answer)
open End.Accord (Case page)
open Call (Annexure act)
open Call.Bundle.Trial (two pack k)

def single := {Cost.Trials.book with history:=[e]}
def twice (xs : List Annexure) : Case :=
  let a := {single with dispatch:={single.dispatch with filing:=two},requests:=[pack xs]}
  {a with marks:=[⟨page a,3,.law,true⟩]}
def first := stamp 8 9
def next := {first with slot:=1}
def recorded := [first,next]
def outlay (xs : List Annexure) (ds := recorded) (p := usual) :=
  recover .demand (twice xs) ds p 1
def settlement (xs : List Annexure) (n := 100) :=
  let a := {(twice xs) with history:=[Ledger.money 1 12 1 8 n]}
  (End.Accord.Closing.report .term ⟨a,none,none⟩).map (fun b => (b.1,b.2.1))
def stop (xs : List Annexure) (i := 0) (what := act) :=
  let s := Pause.Docket.Example.see (.annex i what)
  Pause.Docket.assess {Pause.Docket.Example.sample s with p:=two,f:=pack xs}

theorem issued :
    outlay [act]=none ∧ outlay [act,k]=some 50 ∧ outlay [k,act]=some 50 ∧
    outlay [act,act]=some 50 ∧ outlay [k,k]=none ∧
    outlay [act,k] [next,first]=some 50 ∧
    outlay [act,k] [next,first] {usual with price:=0}=some 50 ∧
    outlay [act,k] [next,first] coveredByBank=some 0 ∧
    outlay [act,k] [first]=none ∧ outlay [act,k] [first,first]=none ∧
    outlay [act,k] [first,{next with slot:=2}]=none ∧
    outlay [act,k] [first,{next with demand:=99}]=none ∧
    outlay [act,k] [first,{next with exhibit:=8}]=none ∧
    outlay [act,k] [first,{next with dated:=10}]=none ∧
    outlay [act,k] [first,{next with actual:=some false}]=some 50 ∧
    outlay [act,k] [first,{next with form:=false}]=none ∧
    outlay [act,k] [first,{next with guarantee:=6}]=none := by
  repeat' first | apply And.intro | rfl

theorem positive :
    answer single [stamp 8 9,note 8 9]=(50,50,0,some 50) ∧
    answer {single with history:=[e,Ledger.money 2 12 2 99 0]} [stamp 8 9,note 8 9]=(50,50,0,some 50) ∧
    answer {single with history:=[e,Ledger.money 2 12 2 99 1]} [stamp 8 9,note 8 9]=(51,50,1,none) ∧
    recover .demand {twice [act,k] with history:=[Ledger.money 1 11 1 8 50]} recorded usual 1=none ∧
    recover .demand {twice [act,k] with history:=[Ledger.money 1 11 2 8 50]} recorded usual 1=some 50 := by
  repeat' first | apply And.intro | rfl

theorem compare :
    settlement [act]=none ∧ settlement [act,k]=some (true,100) ∧
    settlement [k,act]=some (true,100) ∧ settlement [k,k]=none ∧
    settlement [k,act] 99=some (false,99) ∧
    stop [act]=none ∧ stop [act,k]=some (.yes,100) ∧
    stop [k,act]=some (.no,100) ∧ stop [k,act] 1=some (.yes,100) ∧ stop [k,k]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Cost.Audit.NumberedTests
