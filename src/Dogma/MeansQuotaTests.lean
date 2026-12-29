import Dogma.MeansQuestionTests
import Dogma.MeansDate
set_option autoImplicit false
set_option maxHeartbeats 10800000
namespace Dogma.Secondary.Means.Instant
open Offset

namespace Test
open Dogma.Secondary.Trials

def afterCall (n : Nat) (day : Nat) :=
  withAnswer (item 0 noOther) (some (reply n (some ⟨day,3⟩) day))
def toMe (k : Nat) :=
  {item 0 with
    papers:=(fun i => if i=k then some {paper with uid:=k} else none)
    entries:=[{served with what:=.delivery k 2}]}

def twice (d : Facts := finite facts) : Docket :=
  let y := {paper with uid:=32,time:=⟨3,3⟩}
  {item 0 d with
    papers:=(fun j => if j=31 then some paper else if j=32 then some y else none)
    entries:=[served,⟨15,18,⟨3,4⟩,.delivery 32 2⟩]}
def clip : View := {quota:=.periodClip}
def refuse : View := {quota:=.periodRefuse}
def bothPaid := {real (finite facts) with entries:=[served,paid false 20]}
def period : View := {repeatRule:=.collective 3}

theorem timeMatters :
    ask {} (afterCall 101 7) cut 1=some .yes ∧
    ask {} (afterCall 100 7) cut 1=some .yes ∧
    ask {} (afterCall 101 6) cut 1=none ∧
    ask {} (afterCall 100 6) cut 1=some .yes ∧
    ask {} (toMe 3) cut 1=none ∧ ask {} (toMe 5) cut 1=none ∧
    ask {} (toMe 14) cut 1=none ∧
    covered (toMe 31)=[[70,70,0,0,0,0,0,30]] ∧
    covered (real facts) {law:={hearing:={view:={early:=.carryForward}}}}=[[8]] := by
  repeat' first | apply And.intro | rfl

theorem wholePeriod :
    covered (twice (finite facts)) clip=[[60,0,0,60,60,0,0,40]] ∧
    covered (twice (finite facts)) refuse=[[70,10,0,60,60,0,0,30]] ∧
    covered (twice (finite facts)) period=[[40,40,0,0,0,0,0,60]] ∧
    covered (real (finite facts)) clip=[[70,10,0,60,60,0,0,30]] ∧
    covered (real (finite facts)) period=[[70,40,0,30,30,0,0,30]] ∧
    covered bothPaid clip=[[50,10,0,40,40,0,20,30]] ∧
    covered (twice {facts with ban:={(finite facts).ban with scope:={byParty:=some 2,above:=40}}})
      clip=[[40,40,0,0,0,0,0,60]] ∧
    ask clip (twice (finite facts)) cut 61=some .no ∧
    ask clip (twice (finite facts)) cut 60=some .yes ∧
    ask refuse (twice (finite facts)) cut 60=some .yes := by
  repeat' first | apply And.intro | rfl

def moreThanForty : Docket :=
  {real (finite facts) with
   papers:=fun i => if i=31 then some {paper with what:={paper.what with amount:=41}} else none}
theorem excess :
    covered moreThanForty clip=[[60,0,0,60,60,0,0,40]] ∧
    covered moreThanForty refuse=[[100,40,0,60,60,0,0,0]] ∧
    covered moreThanForty period=[[100,40,0,60,60,0,0,0]] := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Secondary.Means.Instant
