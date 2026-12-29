import Dogma.MeansQuestion
import Dogma.MeansInstantTests
set_option autoImplicit false
set_option maxHeartbeats 10500000
namespace Dogma.Secondary.Means.Instant
open Offset

namespace Test
open Dogma.Secondary.Trials

def ask30 (n : Nat) :=
  ask {} {item 0 noOther 60 with entries:=[paid false 30]} cut n

theorem partialCase :
    ask30 30=some .yes ∧ ask30 31=some .unknown ∧ ask30 50=some .unknown ∧
    ask30 60=some .unknown ∧ ask30 61=some .no ∧ ask30 0=none ∧
    ask {} (item 100 {noOther with right:=.unknown}) cut 1=some .no ∧
    ask {} (item 0 {noOther with right:=.unknown}) cut 1=some .unknown ∧
    ask {} (item 0 {noOther with right:=.no}) cut 1=some .no ∧
    ask {} (item 0 {noOther with right:=.conflict}) cut 1=some .conflict ∧
    ask {} (item 0 {facts with otherRight:=.unknown}) cut 1=some .unknown ∧
    ask {} (item 0 {facts with otherRight:=.conflict}) cut 1=some .conflict ∧
    ask {} {item 0 with entries:=[paid true 101]} cut 1=none := by
  repeat' first | apply And.intro | rfl

def late : Facts := {facts with opposite:={facts.opposite with term:=.on ⟨7,0⟩}}
def old : Facts := {facts with opposite:={facts.opposite with expiry:=some ⟨6,4⟩}}
def belief : Facts := {facts with reasonable:=true}

theorem policyMatters :
    ask {} (item 0 late) cut 1=some .yes ∧
    ask {} (item 0 {late with canPrepay:=true}) cut 1=some .no ∧
    ask {} (item 0 {late with otherBirth:=⟨7,1⟩}) cut 1=none ∧
    ask {} (item 0 old) cut 1=some .no ∧
    ask {law:={hearing:={view:={expiry:=.both}}}} (item 0 old) cut 1=some .yes ∧
    ask {} (item 0 belief) cut 1=some .no ∧
    ask {law:={hearing:={objection:=.justifiedBelief}}} (item 0 belief) cut 1=some .yes ∧
    ask {} (item 0 {facts with ban:={facts.ban with law:=.unknown}}) cut 100=some .unknown ∧
    ask {} (item 0 {facts with ban:={facts.ban with second:=.support}}) cut 100=some .yes ∧
    ask {} (item 0 {facts with principal:={facts.principal with expiry:=some ⟨6,4⟩}}) cut 1=some .yes := by
  repeat' first | apply And.intro | rfl

def noAnswer (whenDue : Moment) := {item 0 noOther with
    history:=⟨{call with what:={call.what with deadline:=some whenDue}},none⟩}

theorem rightDay :
    ask {} (noAnswer ⟨6,5⟩) cut 1=some .no ∧
    ask {} (noAnswer ⟨6,4⟩) cut 1=some .yes ∧
    ask {} {item 0 noOther with history:=⟨call,some (reply 0 (some last))⟩} cut 1=some .no ∧
    ask {} {item 0 noOther with history:=⟨call,some (reply 0 (some ⟨6,0⟩))⟩} cut 1=some .yes ∧
    ask {} (item 60 (finite facts)) cut 1=some .unknown ∧
    ask {} (item 60 (finite facts)) cut 41=some .no ∧
    ask {treatment:=.complete} (item 60 (finite facts)) cut 50=some .unknown ∧
    ask {treatment:=.exhaust} (item 60 (finite facts)) cut 1=some .no := by
  repeat' first | apply And.intro | rfl



def moved (n : Nat) :=
  {item 0 noOther with entries:=[paid false n 14 ⟨6,4⟩]}
theorem actuallyPaid :
    covered (item 100 noOther)=[[100,0,100,0,0,0,0,0]] ∧
    covered (moved 100)=[[0,0,0,0,0,0,100,0]] ∧
    covered (moved 60)=[[40,0,0,40,40,0,60,0]] ∧
    ask {} (moved 60) cut 40=some .yes ∧
    ask {} (moved 60) cut 41=some .no ∧
    ask {} {moved 60 with entries:=(moved 60).entries ++ (moved 60).entries} cut 40=none := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Secondary.Means.Instant
