import Dogma.InsideShareStage
import Dogma.InsideShareTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6600000
namespace Dogma.Plural.InsideShare.Panel.Tests
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty)
open Active.Trials (wire)
open Stage
def make (p : Person) (n := 12) : Request :=
  ⟨External.Tests.hist (Expense.Tests.tri n) [wire 31 20 5 10 2 10,wire 32 21 7 10 4 p],
    10,20,.yes,.yes,[],[]⟩
def both := make 11
def solo := make 10
def doc (r : Request) (t : Nat) (ds : Table) (multi := true) : Edition :=
  ⟨⟨duty r,r.payer,⟨10,t⟩,.price ds⟩,multi,none⟩
def votes (e : Edition) := InsideShare.Tests.votes e
def single := doc solo 1 [(11,4),(12,6),(10,2)] false
def one : Sheet := ⟨11,12,⟨12,0,0⟩,⟨2,4,6⟩,⟨0,0,4,0,6,0⟩⟩
def other := {duty solo with group:={(duty solo).group with payers:=⟨10,[11,13]⟩}}
def rival : Contract.Deed := ⟨other,10,⟨10,1⟩,.price [(10,4),(11,5),(13,3)]⟩
def mixed := {solo with signatures:=Expense.Tests.sign single.deed ++ Expense.Tests.sign rival [10,11,13]}
def later := doc both 6 [(11,8),(10,4),(12,0)]
def delta : Sheet := ⟨11,12,⟨5,7,0⟩,⟨4,8,0⟩,⟨0,0,1,0,0,0⟩⟩

theorem opposing :
    conclude mixed []=some (single,one) ∧ Payout.award mixed=none ∧
    read mixed [] 11 20 3=((some ⟨12,12,0,0⟩,some 0,some false),none) ∧
    allocate {mixed with signatures:=mixed.signatures.reverse} []=none ∧
    allocate {solo with signatures:=Expense.Tests.sign single.deed ++
      Expense.Tests.sign rival [10,11]} []=some (single,one) ∧
    allocate solo (votes single)=some (single,one) ∧
    allocate both (votes later)=some (later,delta) ∧
    allocate solo (votes single ++ InsideShare.Tests.votes ⟨rival,false,none⟩ [10,11,13])=none := by
  repeat' first | apply And.intro | rfl

def partialCase := make 11 15
def clause := doc partialCase 1 [(10,3),(11,7),(12,2)]
def marksFor (x : Nat) := (votes clause).map fun v => Consent.mk v x
def remit2 : Sheet := ⟨11,12,⟨5,7,0⟩,⟨3,7,2⟩,⟨0,0,0,0,2,0⟩⟩
def prior : Passive.Step := ⟨71,17,⟨10,6⟩,⟨7,.paid 12 10 (.money 1) 2⟩⟩

theorem remaining :
    read partialCase (votes clause) 11 20 3=((some ⟨5,5,7,3⟩,some 3,some true),none) ∧
    stage partialCase (marksFor 12) clause 12=some remit2 ∧
    stage partialCase (marksFor 11) clause 12=none ∧
    stage partialCase (marksFor 12) clause 11=none ∧
    stage partialCase (marksFor 12 ++ marksFor 11) clause 12=none ∧
    stage partialCase ((marksFor 12).drop 1) clause 12=none ∧
    stage {partialCase with internal:=[prior]} (marksFor 12) clause 12=none ∧
    stage {partialCase with x:={partialCase.x with asOf:=⟨10,3⟩}} (marksFor 12) clause 12=none ∧
    allocate {partialCase with internal:=[prior]} (votes clause)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.InsideShare.Panel.Tests
