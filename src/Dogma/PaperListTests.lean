import Dogma.PaperList
import Dogma.PledgeTrials
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
namespace Dogma.Personal.Papers.Listing.Tests
open Transfer Transfer.Collateral Exceptions

def b : Case := {Trial.matter 100 100 40 with cut:=⟨5,1⟩}
def cert (id : Key) (q : Subject) : Sheet := ⟨id,1,b.payment.primary.b,q⟩
def first := cert 10 .main
def second := cert 11 .main
def more := cert 12 (.extra 9)
def mine := cert 13 (.surety 100)
def all : File := ⟨[first,second,more,mine],.yes⟩
def hand (j : Nat) (p : Sheet) : Visit := ⟨20+j,11,⟨3,j⟩,⟨1,2,100,5,p⟩⟩
def a := hand 1 first
def d := hand 2 second
def g := hand 3 more
def h := hand 4 mine
def run (es : List Visit) (v:=Viewpoint.quotation) (x:=b) (f:=all) :=
  (dossier x v f es).map fun y => (y.1.successor.units,y.2)

theorem set :
    run []=some (40,.remaining [first,second]) ∧
    run [a,hand 2 first]=some (40,.remaining [second]) ∧
    run [a,d]=some (40,.remaining []) ∧
    run [a,d] .exposition=some (40,.remaining [more]) ∧
    run [a,d,g] .exposition=some (40,.remaining []) ∧
    run [a,d,g] .printed=some (40,.remaining [mine]) ∧
    run [h] .printed=some (40,.remaining []) ∧
    run [a,d] .quotation {b with cut:=⟨3,1⟩}=some (40,.remaining [second]) := by
  repeat' first | apply And.intro | rfl

def missing := some (40,Status.remaining [second])
theorem substitute :
    run [a,hand 2 {second with edition:=2}]=missing ∧
    run [a,hand 2 {second with testifies:=.receipt}]=missing ∧
    run [a,hand 2 {second with testifies:=.endorsement}]=missing ∧
    run [a,{d with what:={d.what with giver:=0}}]=missing ∧
    run [a,{d with what:={d.what with recipient:=0}}]=missing ∧
    run [a,{d with what:={d.what with receipt:=6}}]=missing ∧
    run [a,{d with what:={d.what with basis:=7}}]=missing ∧
    run [{d with time:=⟨2,1⟩},a]=missing ∧
    run [a,{d with time:=⟨5,2⟩}]=missing ∧
    run [a,{d with time:=⟨5,1⟩}]=some (40,.remaining []) := by
  repeat' first | apply And.intro | rfl

theorem title :
    run [a,a]=some (40,.openFacts) ∧
    run [a,d] .quotation b {all with complete:=.unknown}=some (40,.openFacts) ∧
    run [a,d] .quotation b ⟨[first,first],.yes⟩=some (40,.openFacts) ∧
    run [a,d] .quotation {b with clauses:=[{pd .documents with effective:=.unknown}]}=
      some (40,.openFacts) ∧
    run [] .quotation {b with clauses:=[pd .documents]}=some (40,.changed) ∧
    run [] .quotation {b with clauses:=[pd .title]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Papers.Listing.Tests
