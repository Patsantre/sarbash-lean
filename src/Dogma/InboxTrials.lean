import Dogma.InboxReport
import Dogma.ImmediateFlowTests
import Dogma.NoticeStandardTrials
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 35000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

namespace Trials
open Samples Check Pilot
def fund (aware : Option EventId := some 7) :=
  let i := Pair.Trials.history 2
    [{Comparison.tick 4 (.paid 4 1 2 1) with order:=14},
     {Comparison.tick 7 (.paid 4 1 2 1) with order:=27}] []
  {i with base:={i.base with awareness:=fun id => some ⟨1,0,⟨aware.map (fun n => id==n),some false⟩⟩}}
def sent (a b : Nat) (p : Dogma.Evidence) : Message :=
  ⟨3,17,2,4,⟨⟨1,a⟩,.yes⟩,some ⟨⟨1,b⟩,p⟩⟩
def slow := sent 4 29 .no
def fast := sent 5 18 .yes
def pack (ms : List Message) := {at80 with mail:=ms}
def sample (i : Integrated.Request) (s : Packet) (q : Question) :=
  (review i s q).2.toOption.map fun r =>
    (r.1.sent,r.1.received,r.2.toOption.map fun rs => rs.map fun t =>
      (t.missed,t.common,t.items.map fun a =>
        (a.event.source,a.event.permitted.refund,a.event.permitted.regress,a.event.decision)))
def run (ms : List Message) (q := both .literal) (i := fund (some 7)) :=
  sample i (pack ms) q
def traceBook (i s q) :=
  (review i s q).1.toOption.map fun rs => rs.map fun a =>
    (a.id,a.cash.proposed,a.cash.payments.map (·.payment),a.cash.paid,a.file.received,a.returned)

def pair (v : Bool) := [(4,true,true,Outcome.unchosen),(7,true,v,Outcome.unchosen)]
def twoWays := (true,[Path.refund,Path.repeatRegress],pair true)
def commonOne := (false,[Path.refund],pair false)
def stopped := (false, ([] : List Path),[(4,false,false,Outcome.unchosen),(7,false,false,Outcome.unchosen)])
def beforeAndAfter := some (Finding.performed,Finding.performed,some [commonOne])



theorem crossed :
    (consult (fund (some 7)) (pack [slow,fast]) (both .literal)).toOption=none ∧
    run [slow,fast]=beforeAndAfter ∧ run [fast,slow]=beforeAndAfter ∧
    run [slow,fast] (both .literal) (fund none)=beforeAndAfter ∧
    run [slow] (both .literal) (fund none)=some (.performed,.missed,some [twoWays]) ∧
    run [slow,fast] (both .literal .both)=some (.performed,.performed,some [stopped]) ∧
    run [slow,fast] (both .causal)=beforeAndAfter := by
  repeat' first | apply And.intro | rfl

def unknown := sent 5 18 .unknown
theorem oneEstimate :
    run [slow,unknown]=some (.performed,.unknown,some [twoWays,commonOne]) ∧
    run [slow,unknown] (both .literal .both)=some (.performed,.unknown,some [twoWays,stopped]) ∧
    run [slow,unknown] (both .unaware .both)=
      some (.performed,.unknown,some [(true,[.refund],pair false),stopped]) ∧
    run [slow,sent 5 18 .no] (both .literal .both)=some (.performed,.missed,some [twoWays]) := by
  repeat' first | apply And.intro | rfl

def impossible := [sent 4 29 .yes,sent 5 18 .no]
def hole := {pack [slow,fast] with delivered:=⟨.yes,.unknown⟩}
theorem differentFailures :
    casesOf (fund none) (pack impossible) (both .literal)=.error .clash ∧
    casesOf (fund none) hole (both .literal)=.error .partialRecord ∧
    run impossible=some (.performed,.performed,none) ∧
    run [slow,fast] (both .literal) (fund (some 0))=some (.performed,.performed,some []) ∧
    traceBook (fund none) (pack impossible) (both .literal)=some [(4,[],[],0,0,0),(7,[],[],0,0,0)] ∧
    traceBook (fund none) hole (both .literal)=traceBook (fund none) (pack [slow,fast]) (both .literal) := by
  repeat' first | apply And.intro | rfl

theorem wrongOrCollision :
    run [{slow with recipient:=2},fast]=none ∧ run [{slow with sender:=4},fast]=none ∧
    run [{slow with debt:=7},fast]=none ∧ run [{slow with payment:=1},fast]=none ∧
    run [slow,sent 5 14 .no]=none ∧ run [slow,sent 5 27 .no]=none ∧
    run [slow,sent 4 18 .yes]=none ∧ run [slow,sent 5 4 .yes]=none := by
  repeat' first | apply And.intro | rfl

def first : Message := {Bundle.Trial.one with got:=some ⟨⟨4,9⟩,.no⟩}
def again : Message := {Bundle.Trial.two with sent:=⟨⟨4,2⟩,.yes⟩}
def double := given [first,{again with got:=some ⟨⟨4,8⟩,.no⟩}] ⟨4,10⟩
def check (i : Integrated.Request) (r:=FilingReview.Reading.receipt1238) :=
  sample i double (requestOf .delivery .both r)

def result (x : Outcome) := some (Finding.performed,Finding.missed,
  some [(true,[Path.repeatRegress],[(4,true,true,x)])])

theorem award :
    sample (two 2) lateMail (requestOf .delivery)=result (.due 2 1 2 2) ∧
    check (two 2)=result (.due 2 1 2 2) ∧
    check (two 1)=result (.partialReceipt 1 2) ∧
    check (two 1) .proportional=result (.due 2 1 1 1) ∧
    check (two 1) .firstReceipt=result (.due 2 1 2 2) ∧
    check (two 0) .filing1239=result (.due 2 1 2 2) ∧
    check (attempt 2 1)=result (.due 2 1 2 1) ∧
    check (attempt 2 2)=result (.due 2 1 2 0) ∧ check (attempt 2 3)=none := by
  repeat' first | apply And.intro | rfl

theorem moneySurvives :
    sample (two 2) double (requestOf .dispatch)=some (.performed,.missed,some []) ∧
    traceBook (two 2) double (requestOf .dispatch)=some [(4,[.repeatRegress],[5],2,2,0)] ∧
    traceBook (attempt 2 1) double (requestOf .delivery)=some [(4,[.repeatRegress],[5],2,2,1)] ∧
    sample (two 2) (given [first,again] ⟨4,10⟩) (requestOf .delivery)=
      some (.performed,.missed,some []) := by
  repeat' first | apply And.intro | rfl

end Trials

end Dogma.Repeat.Immediate.SeriesLink.Inbox
