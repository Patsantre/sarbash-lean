import Dogma.MembersCommon
import Dogma.SecondaryMembersTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
namespace Dogma.Secondary.Means.Instant.Presentation.Members.Receipts.Trial
open Capital Members.Tests

def pay (i p u n : Nat) : Entry := ⟨i,17,⟨6,u⟩,⟨7,p,1,.money 1,n⟩⟩
def part := pay 21 3 2 37
def last := pay 22 4 4 25
def posted (e : Entry) : Attribution := ⟨e,e.time,.yes⟩
def ask (n : Nat) (p:=4) := {send n with what:={(send n).what with against:=p}}
def due (ys : List Entry) (n := 1) (p:=4) (xs := ys.map posted) :=
  review .whenAsked {} (paidCo 40 ys) (ask n p) xs

theorem oneDebt :
    Members.Tests.test .whenAsked (paidCo 40 [part]) 23 4=none ∧
    due [] 60=some (.inside (.assessed .yes)) ∧ due [] 61=some (.inside (.assessed .no)) ∧
    due [part] 23=some (.inside (.assessed .yes)) ∧
    due [part] 24=some (.inside (.assessed .no)) ∧
    due [part] 23 3=due [part] 23 4 ∧
    due [part,last]=some (.inside (.spent 2)) ∧
    due [part,last] 1 3=some (.inside (.spent 2)) ∧
    due [part,last] 1 5=some .outside ∧
    current (paidCo 40 [part,last]) (ask 1)=⟨100,0,2⟩ ∧
    sheet (paidCo 40 [part,last]) (ask 1)=[⟨owe 40,40⟩,⟨part,37⟩,⟨last,23⟩] ∧
    due [pay 23 3 2 60]=due [pay 23 2 2 60] ∧
    due [pay 23 2 2 60] 1 4 []=some (.inside (.spent 0)) ∧
    due [pay 23 3 2 60] 1 4 []=none := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    due [part] 1 4 []=none ∧
    due [part] 1 4 [{posted part with toward:=.unknown}]=none ∧
    due [part] 1 4 [posted part,{posted part with toward:=.no}]=none ∧
    due [part] 1 4 [{posted part with atTime:=⟨6,1⟩}]=none ∧
    due [part] 1 4 [{posted part with atTime:=⟨6,6⟩}]=none ∧
    due [part] 23 4 [posted part,posted part]=due [part] 23 ∧
    due [part] 23 4 [posted (pay 21 3 2 30)]=none ∧
    due [part] 23 4 [posted (pay 21 4 2 37)]=none ∧
    due [part,part]=none ∧ due [part,pay 21 4 4 25]=none ∧
    due [part,pay 22 4 2 25]=none ∧ due [last,part]=none ∧
    due [pay 21 5 2 37]=none ∧ due [pay 21 1 2 37]=none ∧
    due [pay 21 3 5 37]=none ∧ due [pay 21 3 6 37] 60=due [] 60 ∧
    due [pay 8 3 2 37]=none ∧ due [pay 5 3 2 37]=none ∧
    due [{part with deal:=18}]=none ∧
    due [{part with what:={part.what with recipient:=2}}]=none ∧
    due [{part with what:={part.what with object:=.money 2}}]=none ∧
    due [extra]=some .outside ∧ current (paidCo 40 [extra]) (ask 1)=⟨40,60,0⟩ ∧
    due [part,{extra with time:=⟨6,4⟩}]=some .outside := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Presentation.Members.Receipts.Trial
