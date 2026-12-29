import Dogma.TakeoverDemand
import Dogma.TakeoverTests
import Dogma.SecondaryReturnTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.Tests
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation
open Secondary.Trials (call basic reply last)
open Test (item facts noOther real)
open Prefix.Tests (first book nextPayment)
open Triangle.Tests (claim full priorForty)

def question (q : Docket) (n : Nat) (x:=simple) (w:=Means.Reading.uncovered) :=
  consider x {treatment:=w} q (send n) .yes
def accepts (q : Docket) (n : Nat) (x:=simple) :=
  (grant x (claim q n)).map fun r => (r.booked.principalLeft,r.canOffset,r.canDebit,r.refusedOrLate)
def baseCase := item 0 noOther
def shift (q : Docket) (d : Moment) := {q with relation:={q.relation with opened:=d}}
def byDate (d : Moment) (u:=Timing.same) := accepts (shift baseCase d) 100 (file a d u)
def prior (d : Moment) := accepts (shift (book [first]) d) 60 (file a d)
def afterDelay (d : Moment) := accepts (shift baseCase d) 100 (postponed d)
def silence := {baseCase with history:=⟨call,none⟩}

theorem changedAt :
    byDate ⟨2,0⟩=some (100,0,0,100) ∧ byDate now=some (100,0,0,100) ∧
    byDate now .later=none ∧ byDate late=none ∧
    afterDelay now=some (100,0,0,100) ∧ afterDelay late=none ∧
    accepts baseCase 100 (postponed now)=none ∧ accepts baseCase 100 (file a late)=none ∧
    prior ⟨2,0⟩=some (60,0,0,60) ∧ prior now=none ∧
    accepts (shift baseCase ⟨0,0⟩) 100 (file a ⟨0,0⟩)=none ∧
    accepts {baseCase with history:={baseCase.history with request:={call with what:={call.what with debtor:=3}}}} 1=none ∧
    consider simple {} baseCase {send 1 with what:={(send 1).what with against:=2}} .yes=none ∧
    question (item 0 noOther 0) 1=some (.assessed .no) ∧
    question silence 100=some (.assessed .yes) ∧
    question {silence with history:=⟨{call with what:={call.what with deadline:=none}},none⟩} 1=
      some (.assessed .no) ∧
    question {baseCase with history:=⟨call,some (reply 0 (some ⟨7,1⟩))⟩} 100=some (.assessed .yes) := by
  repeat' first | apply And.intro | rfl

def changedFunds (n : Nat) := item n {facts with opposite:=Means.Trials.passive 40}
def byReading (w : Means.Reading) (n : Nat) := question (changedFunds 70) n simple w
theorem money :
    accepts baseCase 100=some (100,0,0,100) ∧
    accepts (book [first]) 60=some (60,0,0,60) ∧
    accepts (book [first,nextPayment]) 40=some (40,0,0,60) ∧
    accepts (item 40 noOther) 60=some (100,0,40,100) ∧
    question (item 100 noOther) 1=some (.assessed .no) ∧
    question (item 0 facts) 1=some (.assessed .no) ∧
    question (book [first 100]) 1=some (.spent 0) ∧
    question (book [first] 100) 1=some (.oversized 60) ∧
    question (book [first]) 61=some (.assessed .no) ∧
    byReading .uncovered 10=some (.assessed .unknown) ∧
    byReading .uncovered 31=some (.assessed .no) ∧
    byReading .exhaust 1=some (.assessed .no) ∧
    byReading .complete 100=some (.assessed .unknown) ∧
    question (changedFunds 0) 60=some (.assessed .yes) ∧
    question (changedFunds 0) 61=some (.assessed .no) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Tests
