import Dogma.DemandAgainStatement
import Dogma.WritRequestsTests
import Dogma.SecondaryBatchNetTests



set_option autoImplicit false
namespace Dogma.DemandAgain
open Secondary Secondary.Triangle Secondary.Triangle.Opposition
open Secondary.Correspondence.Settlement
open Writ Writ.Requests

namespace Tests
open Means.Instant.Test (noOther item)
set_option maxRecDepth 18000
set_option maxHeartbeats 8500000


def payment (n : Nat) : Payment :=
  let rel := Trials.basic n
  let base := item 0 {noOther with principal:={noOther.principal with b:=Trials.debt n}} n
  let earlier := {Trials.call with what:={Trials.call.what with amount:=n}}
  let f := {base with relation:=rel,history:={base.history with request:=earlier}}
  ⟨Triangle.Tests.claim f n,[],Triangle.Tests.money n,⟨10,1⟩,.yes⟩

def docs (p : Payment) : Notice.File :=
  ⟨some ⟨151,17,⟨8,0⟩,p.x.demand⟩,
    [⟨152,17,⟨9,4⟩,⟨3,2,8⟩⟩],[⟨153,17,⟨9,7⟩,⟨3,2,151⟩⟩],.yes⟩

def file (n : Nat) (h : Warning.Horizon) : Requests.File :=
  ⟨.primary,.receipt,.ordinary,h,.maximum,payment n,[],docs (payment n),⟨67,2,1,17,7,8,.yes⟩,.yes⟩
def paid := file 1 .paid
def live := file 1 .review
def before (n : Nat) : Bill := ⟨161,17,⟨9,6⟩,title paid.p n⟩
def later (n : Nat) : Bill := ⟨162,17,⟨9,8⟩,title paid.p n⟩
def big := asking (before 2)
def small := asking (before 1)
def corrected := later 1
def list (a : Step) := [a,asking corrected]

theorem real_one :
    paid.p.x.file.relation.debt.units=1 ∧ paid.p.x.file.relation.bound=1 ∧
    paid.p.x.file.history.request.what.amount=1 ∧ paid.p.x.demand.what.amount=1 ∧
    paid.p.actual.what.units=1 ∧ paid.p.actual.time=⟨9,5⟩ ∧
    root paid ⟨9,5⟩=some ⟨3,2,17,7,42,⟨9,5⟩,1⟩ ∧
    Requests.valid paid ⟨9,8⟩ (list big)=true ∧ repaid (list big)=0 ∧
    allow paid.p 1 1 big=false ∧ allow paid.p 1 1 (asking corrected)=true := by
  repeat' first | apply And.intro | rfl

def warn : Order := ⟨.warn,3,2,17,7,8,⟨6,5⟩,.paid⟩
def join (h : Warning.Horizon) : Order := ⟨.join,3,2,17,7,151,⟨8,0⟩,h⟩

theorem duties :
    issue .ordinary .review live.p.x live.notices ⟨6,5⟩ .warn=some warn ∧
    issue .ordinary .review live.p.x live.notices ⟨6,5⟩ .join=none ∧
    issue .ordinary .review live.p.x live.notices ⟨8,0⟩ .join=some (join .review) ∧
    audit live ⟨9,4⟩ .warn=some ⟨warn,true,.timely⟩ ∧ checkAt live ⟨9,4⟩=none ∧
    audit live ⟨9,6⟩ .join=some ⟨join .review,true,.absent⟩ ∧
    audit paid ⟨9,6⟩ .join=some ⟨join .paid,true,.absent⟩ ∧
    audit live ⟨9,8⟩ .join=some ⟨join .review,true,.timely⟩ ∧
    audit paid ⟨9,8⟩ .join=some ⟨join .paid,true,.late⟩ ∧
    audit paid ⟨9,8⟩ .warn=some ⟨warn,true,.timely⟩ := by
  repeat' first | apply And.intro | rfl

theorem correctedRequest :
    Requests.reply paid [small] corrected=some (1,.yes) ∧
    Requests.reply paid [big] corrected=none ∧ Requests.reply live [big] corrected=none ∧
    replyAgain paid [] (before 2)=none ∧ replyAgain live [] (before 2)=none ∧
    replyAgain paid [big] (later 2)=none ∧ replyAgain paid [big] corrected=some (1,.yes) ∧
    replyAgain live [big] corrected=some (1,.no) ∧
    replyAgain live [] (before 1)=some (1,.yes) ∧ replyAgain paid [] (before 1)=some (1,.yes) ∧
    replyAgain live [small] corrected=some (1,.no) ∧ replyAgain paid [small] corrected=some (1,.yes) := by
  repeat' first | apply And.intro | rfl

theorem cuts :
    ledgerAt live (list big) ⟨9,6⟩=
      some ⟨title live.p 1,⟨[⟨big,1,1,false,none⟩],1⟩,false⟩ ∧
    ledgerAt live (list big) ⟨9,7⟩=
      some ⟨title live.p 1,⟨[⟨big,1,1,false,none⟩],1⟩,true⟩ ∧
    ledgerAt live (list big) ⟨9,8⟩=
      some ⟨title live.p 1,⟨[⟨big,1,1,false,none⟩,⟨asking corrected,1,1,true,some .no⟩],1⟩,true⟩ ∧
    ledgerAt paid (list big) ⟨9,8⟩=
      some ⟨title paid.p 1,⟨[⟨big,1,1,false,none⟩,⟨asking corrected,1,1,false,some .yes⟩],1⟩,false⟩ ∧
    ledgerAt live (list small) ⟨9,8⟩=
      some ⟨title live.p 1,⟨[⟨small,1,1,false,some .yes⟩,⟨asking corrected,1,1,true,some .no⟩],1⟩,true⟩ ∧
    ledgerAt live (list small) ⟨9,8⟩=Requests.evaluate live (list small) ⟨9,8⟩ := by
  repeat' first | apply And.intro | rfl

def two := file 2 .paid
def transfer (face value id pos : Nat) : Step :=
  ⟨id,17,⟨11,pos⟩,.pay (title two.p face) ⟨42,2,3,.money 1,value⟩⟩
def got := transfer 2 1 192 1
def after (n : Nat) : Bill := ⟨193,17,⟨11,2⟩,title two.p n⟩
def finalAsk : Bill := ⟨194,17,⟨11,3⟩,title two.p 1⟩
def refundThen (n : Nat) := [got,asking (after n)]

theorem correctedAfterReturn :
    root two ⟨11,3⟩=some (title two.p 2) ∧ repaid (refundThen 2)=1 ∧
    Requests.valid two ⟨11,3⟩ (refundThen 2++[asking finalAsk])=true ∧
    Requests.reply two (refundThen 1) finalAsk=some (1,.yes) ∧
    Requests.reply two (refundThen 2) finalAsk=none ∧
    replyAgain two [got] (after 2)=none ∧ replyAgain two [] (after 2)=some (2,.yes) ∧
    replyAgain two (refundThen 2) finalAsk=some (1,.yes) ∧
    replyAgain two (refundThen 1) finalAsk=some (1,.yes) ∧
    replyAgain (file 2 .review) (refundThen 2) finalAsk=some (1,.no) ∧
    ledgerAt two (refundThen 2++[asking finalAsk]) ⟨11,3⟩=
      some ⟨title two.p 2,⟨[⟨got,2,1,false,none⟩,⟨asking (after 2),1,1,false,none⟩,
        ⟨asking finalAsk,1,1,false,some .yes⟩],1⟩,false⟩ := by
  repeat' first | apply And.intro | rfl

def paidOut := refundThen 2++[asking finalAsk,transfer 2 1 195 4]
def lateAsk : Bill := ⟨196,17,⟨11,5⟩,title two.p 1⟩

theorem cashAttacks :
    replyAgain two (refundThen 2++[asking finalAsk]) lateAsk=some (1,.yes) ∧
    (ledgerAt two paidOut ⟨11,5⟩).map (fun z => z.account.left)=some 0 ∧
    replyAgain two paidOut lateAsk=none ∧
    ledgerAt two (paidOut++[transfer 2 1 196 5]) ⟨11,5⟩=none ∧
    ledgerAt two (paidOut++[transfer 2 1 196 5]) ⟨11,4⟩=ledgerAt two paidOut ⟨11,4⟩ ∧
    ledgerAt two (refundThen 2++[transfer 2 2 195 4]) ⟨11,4⟩=none ∧
    replyAgain two [got,got] finalAsk=none ∧
    replyAgain two [got,transfer 2 1 192 2] finalAsk=none ∧
    replyAgain two [transfer 2 0 192 1] finalAsk=none ∧
    replyAgain two [transfer 1 1 192 1] finalAsk=none ∧
    replyAgain two [{got with what:=.pay (title two.p 2) ⟨42,2,1,.money 1,1⟩}] finalAsk=none ∧
    replyAgain two [{got with what:=.pay (title two.p 2) ⟨42,2,3,.money 2,1⟩}] finalAsk=none ∧
    replyAgain two [asking (after 2),got] finalAsk=none ∧
    replyAgain two [asking (after 2),transfer 2 1 195 3] lateAsk=some (1,.yes) := by
  repeat' first | apply And.intro | rfl

def wrong (t : Title) := replyAgain paid [{big with what:=.ask t}] corrected
def held (x : Evidence) := replyAgain {paid with objection:={paid.objection with heldThen:=x}} [big] corrected
def changed (a : Notice.File) := replyAgain {live with notices:=a} [big] corrected

theorem identityAttacks :
    wrong (title paid.p 0)=none ∧ replyAgain paid [big] (later 0)=none ∧
    wrong {title paid.p 2 with paid:=41}=none ∧ wrong {title paid.p 2 with creditor:=1}=none ∧
    wrong {title paid.p 2 with debtor:=1}=none ∧ wrong {title paid.p 2 with debt:=6}=none ∧
    wrong {title paid.p 2 with start:=⟨9,4⟩}=none ∧
    replyAgain paid [{big with deal:=19}] corrected=none ∧
    replyAgain paid [{big with uid:=162}] corrected=none ∧
    replyAgain paid [{big with uid:=153}] corrected=none ∧
    replyAgain paid [{big with time:=⟨9,7⟩}] corrected=none ∧
    replyAgain paid [{big with time:=⟨9,5⟩}] corrected=none ∧
    replyAgain paid [big] {corrected with what:={corrected.what with paid:=41}}=none ∧
    replyAgain {paid with objection:={paid.objection with previous:=151}} [big] corrected=none ∧
    replyAgain {paid with complete:=.unknown} [big] corrected=none ∧
    replyAgain {paid with p:=Triangle.Tests.sure} [big] corrected=none ∧
    held .unknown=some (1,.unknown) ∧ held .conflict=some (1,.conflict) ∧ held .no=some (1,.no) ∧
    changed {live.notices with complete:=.unknown}=none ∧
    changed {live.notices with letters:=[]}=some (1,.yes) ∧
    changed {live.notices with joins:=[⟨153,17,⟨9,7⟩,⟨3,2,8⟩⟩]}=some (1,.yes) ∧
    changed {live.notices with joins:=[⟨153,17,⟨9,9⟩,⟨3,2,151⟩⟩]}=some (1,.yes) := by
  repeat' first | apply And.intro | rfl

def note : DeliveryNote := ⟨170,17,⟨9,9⟩,⟨2,3,162,67⟩⟩
def response (w : Option DeliveryNote) := reviewPlea paid [big] corrected ⟨9,9⟩ w

theorem separatePlea :
    response none=some ((1,.yes),false) ∧
    response (some note)=some ((1,.yes),true) ∧
    reviewPlea live [big] corrected ⟨9,9⟩ (some note)=some ((1,.no),true) ∧
    reviewPlea paid [big] corrected ⟨9,8⟩ (some note)=some ((1,.yes),false) ∧
    reviewPlea live [] (before 1) ⟨9,8⟩
      (some {note with time:=⟨9,8⟩,what:={note.what with responds:=161}})=some ((1,.yes),true) ∧
    response (some {note with what:={note.what with recipient:=1}})=response none ∧
    response (some {note with what:={note.what with sender:=3}})=response none ∧
    response (some {note with what:={note.what with responds:=161}})=response none ∧
    response (some {note with what:={note.what with ground:=68}})=response none ∧
    response (some {note with time:=⟨9,8⟩})=response none ∧
    response (some {note with uid:=161})=response none ∧
    response (some {note with uid:=153})=response none ∧
    reviewPlea two paidOut finalAsk ⟨11,5⟩ none=none := by
  repeat' first | apply And.intro | rfl



open Requests.Tests (part low high paid10 askNext bill)
def route (s : Requests.File) (face size : Nat) :=
  replyAgain s [paid10 face,asking (askNext 51)] (bill part size 84 4)

theorem versions :
    route low 20 10=some (10,.yes) ∧ route low 20 11=none ∧
    route high 60 10=some (50,.yes) ∧ route high 60 50=some (50,.yes) ∧ route high 60 51=none ∧
    route low 60 10=none ∧ route high 20 10=none ∧
    route (Requests.Tests.series (.overlap 17)) 43 33=some (33,.yes) ∧
    route (Requests.Tests.series (.overlap 41)) 19 1=none ∧
    replyAgain Requests.Tests.live [] Requests.Tests.first=Requests.Tests.original
      Requests.Tests.live [] Requests.Tests.first ∧
    replyAgain Requests.Tests.live [asking Requests.Tests.first] Requests.Tests.second=some (40,.no) ∧
    replyAgain Requests.Tests.frozen [asking Requests.Tests.first] Requests.Tests.second=some (40,.yes) ∧
    replyAgain {Requests.Tests.live with clock:=.dispatch} [] Requests.Tests.first=none := by
  repeat' first | apply And.intro | rfl



def supply := {Requests.Tests.high with p:=Triangle.Tests.full}
def tooHigh : Bill := ⟨79,17,⟨10,5⟩,title supply.p 101⟩
def proper := Opposition.Tests.invoice

theorem batch :
    reviewPlea supply [asking tooHigh] proper ⟨12,1⟩ none=some ((100,.yes),false) ∧
    reviewPlea supply [asking tooHigh] proper ⟨12,1⟩
      (some (noticeOf Batch.Answer.Tests.answered))=some ((100,.yes),true) ∧
    Batch.Answer.Tests.amount supply.p supply.notices (Batch.Answer.Tests.response supply.p 100 none)
      =some (100,0,100,true,0,100) ∧
    Batch.Answer.Tests.amount supply.p supply.notices (Batch.Answer.Tests.response supply.p 100)
      =some (100,0,100,true,30,70) := by
  repeat' first | apply And.intro | rfl




theorem boundaries :
    (ledgerAt two [got,transfer 2 1 193 2] ⟨11,2⟩).map (fun z => z.account.left)=some 0 ∧
    ledgerAt two [got,transfer 2 1 192 2] ⟨11,2⟩=none ∧
    ledgerAt two [got,transfer 2 1 193 1] ⟨11,2⟩=none ∧
    ledgerAt two [got,transfer 2 2 193 2] ⟨11,2⟩=none ∧
    (ledgerAt paid [{big with uid:=153}] ⟨9,6⟩).isSome=true ∧
    ledgerAt paid [{big with uid:=153}] ⟨9,8⟩=none ∧
    replyAgain low [asking (askNext 51)] (bill part 10 84 4)=some (20,.yes) ∧
    replyAgain high [asking (askNext 51)] (bill part 10 84 4)=some (60,.yes) ∧
    replyAgain two (refundThen 0) finalAsk=none ∧
    replyAgain two (refundThen 200) finalAsk=some (1,.yes) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.DemandAgain
