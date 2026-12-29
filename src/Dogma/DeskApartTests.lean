import Dogma.DeskApartNotice
import Dogma.GuaranteeRelianceTests
import Dogma.GuaranteeDeskTests


set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Dogma.Guarantee.Desk.Apart.Probe
open Call (sheet act prescribed)
def seen : Review.Appearance := {Review.old with dated:=9}
def make (joint : Bool) (amount : Nat) (link : Option Bool) (defect : Bool) : Desk.Case :=
  let p := {prescribed with supplements:=(if joint then .together else .linked),deadline:=.dispatch,lastOrdinal:=some 2}
  let copy := Reliance.Trial.make {Reliance.Trial.sent with filing:=p,text:={bank with last:=10,quantity:=.fixed 60}}
  let later := {sheet with sent:=⟨9,2⟩,annexes:=[act],accompaniesRequest:=link}
  let req := {Call.file with requested:=amount,main:={sheet with annexes:=[act]},additions:=[later]}
  let stamps := if joint then [{seen with contents:= !defect}] else [seen,{seen with slot:=1}]
  {file:={copy:=copy,face:=60,request:=req,linked:=11,stamps:=stamps,paid:=[],start:=⟨11,3⟩,duration:=7,release:=none,signs:=[]}
   cut:=⟨45,0⟩,closed:=.yes,calendar:={},span:=.different,close:=9}

def excess := make false 61 none false
def bad := make true 60 none true
def refusal : Refusal := ⟨5,8,3,1,⟨12,1⟩,.annex⟩
def message (k who : Nat) : Message := ⟨⟨5,8,3,who,true,none,⟨16,k⟩,false⟩,.annex⟩

theorem over :
    Desk.defects excess=[] ∧ Desk.refuse excess .command=false ∧
    answer excess .request=some false ∧ defects excess=[.request] ∧
    refuse excess .command=true ∧ notice excess refusal=none ∧
    answer (make false 60 none false) .request=none ∧
    answer (make false 0 none false) .request=some false ∧
    answer {excess with closed:=.unknown} .request=none ∧
    (∀ b : Bool, answer (make false 61 (some b) false) .request=some false) := by
  repeat' first | apply And.intro | rfl | intro b; cases b <;> rfl

theorem excluded :
    Desk.answer bad .annex=none ∧ Desk.notice bad refusal=none ∧
    single bad=true ∧ answer bad .annex=some false ∧ refuse bad .command=true ∧
    supported bad refusal=true ∧ notice bad refusal=some ⟨5,8,3,1,⟨16,9⟩,.annex⟩ ∧
    performed bad refusal []=false ∧ performed bad refusal [message 9 1]=true ∧
    performed bad refusal [message 10 1,message 9 2]=false ∧
    (∀ b : Bool, notice (make true 60 (some b) true) refusal=notice bad refusal) := by
  repeat' first | apply And.intro | rfl | intro b; cases b <;> rfl

def fine := make true 60 none false
theorem separate :
    answer fine .annex=some true ∧ refuse fine .command=false ∧
    supported fine refusal=false ∧ required fine .annex=none ∧
    notice fine refusal=some ⟨5,8,3,1,⟨16,9⟩,.annex⟩ ∧
    notice fine {refusal with recipient:=2}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Desk.Apart.Probe
