import Dogma.AgencyVenue
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Agency.Advance.Trials
open Early Early.Tender Early.Tender.Tests

def file (c : Recipient.Capacity := .valid) : Recipient.File :=
  ⟨cargo.claim,[⟨68,20,7,2,c⟩],[],false⟩
def first (u : Person := 68) : Item Delivery :=
  ⟨4,2,⟨6,1⟩,⟨7,10,u,.thing 8,40⟩⟩
def last (u : Person := 20) (n := 60) :=
  let x := goods n
  {x with prior:=[first],proposed:={x.proposed with what:={x.proposed.what with recipient:=u}}}
def msg (x : File) (r : Response) : Item Message :=
  ⟨3,2,⟨6,3⟩,⟨cargo.claim,20,10,x.proposed,r⟩⟩
def ask (x : File) (r : Response) (h := Evidence.yes) (room := true) :=
  hear .author file x ⟨6,3⟩ (msg x r) room h

theorem exactly :
    (rest (project last)).units=60 ∧
    enter .author file last=some (project last) ∧
    insist .author file last .both .illustration=some false ∧
    insist .author file {last with context:=stated.context} .both .illustration=some true ∧
    ask last .accepted=some (0,false) ∧
    ask last .refused=some (60,true) ∧
    ask last .pending=none ∧ ask last .refused .unknown=some (60,false) ∧
    ask last .refused .yes false=some (60,false) ∧
    ask (last 68) .refused=some (60,true) ∧
    ask (last 68) .accepted=some (0,false) ∧
    ask {last with prior:=[first 20]} .accepted=some (0,false) ∧
    ask (last 20 61) .accepted=none ∧ ask (last 68 19) .accepted=some (41,false) := by
  repeat' first | apply And.intro | rfl

theorem history :
    ask {last with prior:=[first,first]} .accepted=none ∧
    ask {last with prior:=[{first with time:=⟨6,2⟩}]} .refused=none ∧
    ask {last with prior:=[{first with uid:=1}]} .accepted=none ∧
    ask {last with prior:=[{first with uid:=3}]} .accepted=none ∧
    ask {last with prior:=[{first with deal:=3}]} .accepted=none ∧
    ask {last with historyKnown:=false} .accepted=none ∧
    enter .author (file .forged) last=none ∧
    enter .author (file (.revoked false false false)) last=some (project last) ∧
    enter .author (file (.revoked false false false)) (last 68)=none ∧
    hear .author file (last 68) ⟨6,3⟩ (msg last .accepted) true .yes=none ∧
    hear .author file last ⟨6,2⟩ (msg last .accepted) true .yes=none := by
  repeat' first | apply And.intro | rfl

def fromTerms := {last with terms:={last.terms with places:=[]}}
def whereBy (n : Nat) : Venue.Case :=
  ⟨cargo.claim,⟨1,1⟩,.individual 11,.company 21,{},.goods (.carriage (some n) [19])⟩
def dock (c : Venue.Case) (x := fromTerms) :=
  atVenue .explanation .all false c x .author file ⟨6,3⟩ (msg x .refused) true .yes

theorem point :
    dock (whereBy 2)=some (60,true) ∧ dock (whereBy 2) last=some (60,true) ∧
    dock (whereBy 19)=none ∧ dock {whereBy 2 with category:=.goods (.carriage none [2])}=none ∧
    dock (whereBy 2) {last with terms:={last.terms with places:=[⟨.term,9⟩]}}=none ∧
    dock {whereBy 2 with claim:={cargo.claim with key:=8}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Agency.Advance.Trials
