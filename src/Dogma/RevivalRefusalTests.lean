import Dogma.RevivalRefusal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 27000
namespace Dogma.Edict.Treasury.Refusal.Tests
open Export (day goods)
def book := {Residual.file 4 17 with index:=5}
def evidenceOn (a : Claim) (breach finding : Moment) : Entry :=
  let d := Redress.Delay.Trials.fault 9 false
  ⟨a,{d with breach:=⟨goods,breach,.missing⟩,wrongful:=⟨finding,.yes⟩,close:=some (day 19)},true,.yes,.yes⟩
def evidence (a : Claim) := evidenceOn a ⟨9,1⟩ ⟨9,2⟩
def judge (v : Risk.Reading) (a := book) := review (evidence a) (day 20) .late v
def refused (x : Bool) := some (Status.refused,(none : Option (Bond × Moment)),true,some [5,4],x)
def endLater := {book with caseFile:={book.caseFile with due:=day 11}}
def literal := {book with revival:=.literal}
def notified := {book with caseFile:={book.caseFile with refusals:=[Revival.Tests.refuse ⟨17,1⟩]}}
def again := {book with caseFile:={book.caseFile with terms:=.later (day 28),refusals:=[]}}

theorem together :
    judge .exception417=refused false ∧ judge .extend405=refused true ∧
    judge .extend405 endLater=refused false ∧ judge .exception417 endLater=refused false ∧
    judge .exception417 literal=some (.restored,some (goods,day 9),true,none,false) ∧
    judge .exception417 notified=some (.restored,some (goods,day 9),false,none,false) ∧
    judge .exception417 again=some (.restored,some (goods,day 28),false,none,false) ∧
    judge .exception417 (Residual.file 6 17)=some (.refused,none,true,some [],false) ∧
    judge .exception417 (Residual.file 4 16)=none ∧
    review {evidence book with pathsKnown:=.unknown} (day 20) .late .exception417=none ∧
    review {evidence book with historyKnown:=.unknown} (day 20) .late .exception417=none := by
  repeat' first | apply And.intro | rfl
def atBan := evidenceOn book (day 10) ⟨10,1⟩
def oldFile := {evidence book with delay:={(evidence book).delay with
  wrongful:=⟨day 4,.yes⟩,close:=some (day 8)}}
def pending := {evidence book with delay:={(evidence book).delay with close:=none}}
def assessment (e : Entry) := Redress.Fault.resolve .business .text e.delay (day 20)
def decision (e : Entry) := riskProof e (day 20) .extend405
theorem dates :
    assessment (evidence book)=.burden ∧ assessment atBan=.burden ∧
    assessment oldFile=.inconsistent ∧ assessment pending=.pending ∧
    decision (evidence book)=some .yes ∧ decision atBan=some .no ∧
    decision pending=some .unknown ∧ decision oldFile=some .conflict ∧
    riskProof (evidence book) (day 20) .exception417=some .no ∧
    review (evidence book) (day 20) .liable .extend405=refused true ∧
    review (evidence book) (day 20) .liable .exception417=refused false ∧
    review atBan (day 20) .late .extend405=refused false ∧
    review atBan (day 20) .liable .extend405=refused false := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Treasury.Refusal.Tests
