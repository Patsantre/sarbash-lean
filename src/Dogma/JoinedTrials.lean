import Dogma.JoinedProjection
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 20000

namespace Dogma.Joined.Story

theorem witnesses :
    (free,first) ∈ (Public.evaluate (.joined story) : Report).answers ∧
    (covered,second) ∈ (Public.evaluate (.joined story) : Report).answers ∧
    (story.compatible 50 50=true ∧ story.compatible 40 40=true) ∧
    story.compatible 50 40=false ∧ story.compatible 40 50=false := by
  exact ⟨(response_iff story free first).mp rfl,(response_iff story covered second).mp rfl,
    ⟨rfl,rfl⟩,rfl,rfl⟩

theorem calendar :
    response lateCash=some ⟨3,30,0,100,60,20,20,80,0,60,80,0,60,0,0⟩ ∧
    response lateClaim=some {first with preserved:=0} ∧
    response sentOnly=some ⟨3,30,30,70,60,20,0,70,20,60,70,0,60,20,0⟩ ∧
    response afterNotice=some ⟨3,30,30,70,60,0,0,70,20,60,70,0,60,20,0⟩ ∧
    response partialClaim=some {first with preserved:=17} ∧
    response high=some ⟨3,30,30,70,60,70,70,0,25,0,0,0,0,25,0⟩ ∧
    response {story with letter:=setoff 6}=some ⟨3,30,30,70,60,20,6,64,14,60,64,0,60,14,0⟩ ∧
    response {story with cash:=cash 4 140}=some ⟨3,140,100,0,0,0,0,0,20,0,0,0,0,20,0⟩ := by
  repeat' first | apply And.intro | rfl

def noNet : Answer := ⟨3,30,30,70,60,0,0,70,20,60,70,0,60,20,0⟩

theorem origin :
    response atNotice=some noNet ∧
    response atNotice {free with basis:=.list}=some noNet ∧
    response atNotice {free with basis:=.words}=some first ∧
    response between=some noNet ∧
    response between {free with basis:=.list}=some first ∧
    response between {free with basis:=.words}=some first ∧
    response {story with other:={story.other with term:=.on (step 5)}} {free with basis:=.words} =
      some noNet := by
  repeat' first | apply And.intro | rfl

def wrong (x : Delivery) := {story with cash:={story.cash with what:=x}}
def lost : Answer := ⟨3,30,0,100,60,20,20,80,0,60,80,0,60,0,0⟩

theorem paymentRoles :
    response (wrong {story.cash.what with giver:=5})=none ∧
    response (wrong {story.cash.what with object:=.money 99})=some lost ∧
    response (wrong {story.cash.what with recipient:=4})=some lost ∧
    response (wrong {story.cash.what with forKey:=12})=some lost ∧
    response {story with cash:={story.cash with deal:=97}}=some lost ∧
    response {lateCash with cash:={lateCash.cash with what:={story.cash.what with recipient:=3}}}=
      some first := by
  repeat' first | apply And.intro | rfl

def filing (c : Papers) := response {story with court:=c}
def offset (s : Offset.Statement) := response {story with letter:={story.letter with what:=s}}
def noPreservation := {first with preserved:=0}

theorem otherRoles :
    filing {story.court with lender:=2}=some noPreservation ∧
    filing {story.court with debt:=12}=some noPreservation ∧
    filing {story.court with respondent:=1}=some noPreservation ∧
    filing {story.court with security:=15}=some noPreservation ∧
    filing {story.court with route:=.informalDemand}=some noPreservation ∧
    offset {story.letter.what with toParty:=2}=some {noNet with ifServed:=20} ∧
    offset {story.letter.what with fromParty:=4}=some {noNet with ifServed:=20} ∧
    offset {story.letter.what with passive:=13}=some {noNet with ifServed:=20} ∧
    response {story with other:={story.other with obligor:=3}}=some first ∧
    response {story with other:={story.other with currency:=8}}=some noNet := by
  repeat' first | apply And.intro | rfl

def duplicate := {story with cash:={story.cash with uid:=6}}
def tie := {story with cash:=cash 5 30}
def clash := {story with other:={story.other with noBar:=.conflict}}
def barred := {story with other:={story.other with noBar:=.no}}
def wrongNotice := {story with sale:={story.sale with toParty:=4}}
def starts := {story with closing:={story.closing with kind:=.starting}}

theorem refusals :
    (review clash).status=.inconsistent ∧ (review clash).answers=[] ∧
    (review tie).status=.wrongOrder ∧ (review tie).answers=[] ∧
    (review duplicate).status=.wrongOrder ∧ (review duplicate).facts.cash.uid=6 ∧
    (review unproven).status=.incomplete ∧ (review unproven).answers=[] ∧
    (review unproven).facts.cash.what.units=30 ∧
    (review wrongNotice).status=.outside ∧ (review starts).status=.outside ∧
    (review {story with noSuccessor:=.unknown}).status=.incomplete ∧
    (review {story with noSuccessor:=.no}).status=.outside ∧
    (review {story with closing:={story.closing with entity:=4}}).status=.outside := by
  repeat' first | apply And.intro | rfl

theorem optional :
    story.rows.length=6 ∧ uncertain.rows.length=12 ∧
    response uncertain free=some first ∧ response uncertain {free with noBar:=false}=some noNet ∧
    response barred free=none ∧ response barred {free with noBar:=false}=some noNet ∧
    response story {free with noBar:=false}=none := by
  repeat' first | apply And.intro | rfl
theorem bothRoutes :
    response symmetric=some first ∧ response afterNotice=some noNet ∧
    response {symmetric with letter:={symmetric.letter with
      what:={symmetric.letter.what with toParty:=2}}}=some {noNet with ifServed:=20} ∧
    response {symmetric with other:={symmetric.other with term:=.on (step 12)}}=some noNet ∧
    response {symmetric with other:={symmetric.other with obligor:=4}}=none ∧
    response {symmetric with other:={symmetric.other with owner:=4}}=none ∧
    (review {high with other:={high.other with retained:=.unknown}}).status=.incomplete ∧
    (review {high with other:={high.other with retained:=.no}}).status=.outside ∧
    (review {high with other:={high.other with retained:=.conflict}}).status=.inconsistent ∧
    ((response high).map fun r => (r.used,r.counterLeft,r.counterTerminated,r.counterAfter))=
      some (70,25,25,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Joined.Story
