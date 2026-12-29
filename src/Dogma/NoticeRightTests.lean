import Dogma.NoticeRightRecord
import Dogma.CessionMailTrials
import Dogma.NoticePortionsTests
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Repeat.NoticeService.InRight
open NoticeThing (Transfer Letter Mail Report)
open Accepted.Completion (Scope)
open Cession.TermsAt (ledger successor)
namespace Trial
open Tests (t empty answer box author quote)

def transfer (src := 31) (o := Object.right 41) : Transfer :=
  let b : Bond := ⟨7,51,src,.agreement,10,20,.doAct,o,1⟩
  let p : Personal.Instrument :=
    {id:=81,debtor:=10,creditor:=20,surety:=30,formation:=.writtenAgreement,
     effectiveFrom:=5,scope:=.specified 7,totalPaymentLimit:=some 25,
     covers:=fun v => v == .damages}
  let a : Item Delivery := ⟨61,51,t 10,⟨7,10,20,o,1⟩⟩
  let k : Item Accepted.Decision := ⟨62,51,t 12,⟨20,7,61,.yes⟩⟩
  ⟨⟨b,t 4,none⟩,⟨⟨b,t 10,[⟨.term,9⟩]⟩,⟨a,9,true⟩,false,k,[],false⟩,
    .paid,⟨p,.document 51,[b],[51],t 5,0⟩,none⟩
def right := transfer 31
def subject : Cession.Right :=
  ⟨⟨41,72,96,.agreement,40,10,.doAct,.money 1,100⟩,.ordinary,⟨t 90,none,none⟩⟩
def m : Cession.Move := ⟨131,72,41,40,10,20,t 10⟩
def installment (n : Nat) (atPos := 8) : Item Delivery :=
  ⟨111,72,t atPos,⟨41,40,10,.money 1,n⟩⟩
def f : Cession.TermsAt.File :=
  ⟨subject,[installment 40],Cession.Mail.Trials.inbox [],m,true,true,true,t 10,true⟩
def witness : Attachment := ⟨right.file.debt,right.act,subject,m⟩
def exampleCase : Case := ⟨witness,right,f⟩
def response (i : Case) (v := author) (date := 12) :=
  (inspect v i (empty date)).map fun y => (y.holder,y.amount,y.state,y.duty.map Duty.since)
def signal (x : Transfer) (a b : Nat) : Letter :=
  ⟨x.notice.reference,⟨61,7,10,30,⟨t a,.yes⟩,some ⟨t b,.yes⟩⟩,none⟩
def early := signal right 9 15
def posted := signal right 13 14
def mixed := box [early,posted]
def duty : Duty := ⟨right.notice,t 12⟩
def notes (i : Case) (s : Mail) :=
  (inspect author i s).map fun y =>
    (y.observed.map (·.1),y.duty,y.mail.map (fun r => (r.sent,r.delivered)))

theorem rightGap :
    right.file.debt.direct right.act=true ∧
    Accepted.Completion.read quote right.record (t 12)=[.ended] ∧
    covered right .ordinary (t 12)=true ∧
    Parts.inspect quote right [] (empty 12)=[] ∧
    (Parts.inspect quote (transfer 31 (.thing 41)) [] (empty 12)).map (·.duty.map Duty.since)=
      [some (t 12)] ∧
    response exampleCase quote=[(20,60,some .ended,some (t 12))] ∧
    response exampleCase author 9=[] ∧
    response exampleCase author 10=[(20,60,none,none)] ∧
    response exampleCase author 11=response exampleCase author 10 ∧
    response exampleCase author 12=response exampleCase quote ∧
    response exampleCase .delivery 10=[(20,60,some .ended,some (t 10))] := by
  repeat' first | apply And.intro | rfl

def received (k : Evidence) := {exampleCase with transfer:=answer right k}
theorem refusal :
    response (received .no)=[(20,60,some .remains,none)] ∧
    (20,60,some .remains,none) ∈ response (received .unknown) ∧
    (20,60,some .ended,some (t 12)) ∈ response (received .unknown) ∧
    response (received .conflict)=[] ∧
    response {exampleCase with transfer:={right with stopped:=some (t 11)}}=
      [(20,60,some .ended,none)] := by
  repeat' first | apply And.intro | decide

def changing (g : Cession.TermsAt.File) := response {exampleCase with sale:=g}
theorem identity :
    changing {f with payments:=[installment 99]}=[(20,1,some .ended,some (t 12))] ∧
    changing {f with payments:=[installment 100]}=[] ∧
    changing {f with payments:=[installment 40 10]}=[] ∧
    changing {f with move:={m with key:=42}}=[] ∧
    changing {f with move:={m with next:=21}}=[] ∧
    changing {f with initial:={subject with b:={subject.b with source:=97}}}=[] ∧
    changing {f with give:=false}=[] ∧ changing {f with accept:=false}=[] ∧
    changing {f with permitted:=false}=[] ∧
    response {exampleCase with transfer:=transfer 32}=[] ∧
    response {exampleCase with transfer:=transfer 31 (.thing 41)}=[] := by
  repeat' first | apply And.intro | rfl

theorem postedAfter :
    notes exampleCase mixed=[([early,posted],some duty,some (.performed,.performed))] ∧
    (Parts.later duty mixed).letters=[posted] ∧
    notes exampleCase (box [early])=[([early],some duty,some (.missed,.missed))] ∧
    notes exampleCase (box [signal (transfer 32) 13 14])=
      [([signal (transfer 32) 13 14],some duty,none)] := by
  repeat' first | apply And.intro | rfl

end Trial
end Dogma.Repeat.NoticeService.InRight
