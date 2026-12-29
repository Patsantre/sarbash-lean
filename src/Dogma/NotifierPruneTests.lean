import Dogma.NotifierPrune
import Dogma.NotifierClueMinute
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
namespace Dogma.NotifierClue.Incoming.Tests
open Assumption Assumption.Inbox
open NotifierClue.Tests (file book district pair mail before hit proofDate next single letter assent earlyVague)
def terms (ps : List Person) : Clause.Pair :=
  let a := {assent.first.signed with candidates:=some ps}
  ⟨{assent.first with signed:=a},{assent.second with signed:=a}⟩
def dataAt (p : Person) (k : Key) :=
  if k==11 then some (Datum.mk (if p==7 then 42 else 43) before (some proofDate))
  else book.lookup p k
def three : Inventory := ⟨[7,9,10],dataAt,some hit,some proofDate⟩
def facts := {file with book:=three,consent:=terms three.people}
def wrong := single ⟨11,43⟩
def prior := {letter wrong with delivered:=some before}
def checked (ms : List Notice) := evidenced facts ms hit proofDate
def others := [prior,mail]
theorem earlier :
    candidates (.byDate proofDate) three before wrong=[9,10] ∧
    possible (.byDate proofDate) three before wrong 7=false ∧
    candidates (.byDate proofDate) three hit pair=[7] ∧
    known facts others hit proofDate=some .unknown ∧ transfer facts others hit=some .unknown ∧
    effective facts others hit=some (.changed hit) ∧ checked others=some (.changed hit) ∧
    checked [mail,prior]=some (.changed hit) ∧
    checked [prior,prior,mail]=some (.changed hit) ∧
    checked [prior]=some .wait := by
  repeat' first | apply And.intro | rfl

def later := {prior with established:=next}
def unrelated := {prior with recipient:=2}
def districtOnly := {prior with description:=.indirect (single district)}
def amb := {three with lookup:=fun p k => if p==10 && k==11 then some ⟨42,before,some proofDate⟩ else dataAt p k}
def missing := {three with lookup:=fun p k => if p==7 && k==11 then none else dataAt p k}

theorem evidence :
    checked [later,mail]=some .unknown ∧
    effective facts [later,mail] hit=some (.changed hit) ∧
    evidenced facts [later,mail] hit next=some (.changed hit) ∧
    checked [unrelated,mail]=some (.changed hit) ∧
    checked [districtOnly,mail]=some (.changed before) ∧
    checked [earlyVague,mail]=some (.changed before) ∧
    evidenced {facts with book:=amb} others hit proofDate=some .unknown ∧
    evidenced {facts with book:=missing} others hit proofDate=some .unknown ∧
    evidenced file [earlyVague,mail] hit proofDate=some .unknown := by
  repeat' first | apply And.intro | rfl

theorem gaps :
    discard .facts {facts with book:={three with through:=none}} prior=false ∧
    discard (.byDate proofDate) {facts with book:={three with certified:=none}} prior=false ∧
    discard (.byDate proofDate) {facts with book:=missing} prior=false ∧
    discard .facts facts {prior with delivered:=none}=false ∧
    discard .facts facts {prior with delivered:=some ⟨3,0⟩}=false ∧
    discard (.byDate proofDate) facts later=false ∧
    discard (.byDate next) facts later=true := by
  repeat' first | apply And.intro | rfl
end Dogma.NotifierClue.Incoming.Tests
