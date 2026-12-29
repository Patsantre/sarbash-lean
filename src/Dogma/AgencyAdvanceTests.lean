import Dogma.AgencyAdvanceHistory
import Dogma.AgencyEarlyTests
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Agency.Advance.Later.Checks
open Early Early.Tender Early.Tender.Tests Advance.Trials Ledger

def initial := {first with time:=⟨5,7⟩}
def transfer (p := 1) (n := 40) (u := 20) : Pay :=
  ⟨78,2,⟨6,p⟩,⟨4,68,u,.thing 8,n⟩⟩
def packets (ys : List Pay) := [Leg.mk initial ys]
def document (ys : List Pay) (n := 60) := {goods n with prior:=initial::ys}
def askAt (ys : List Pay) (r : Response) (n := 60) (c:=Recipient.Capacity.forged)
    (h:=Evidence.yes) (room:=true) :=
  let x := document ys n
  hear .author (file c) (packets ys) x ⟨6,3⟩ (msg x r) room h
def f := file .none
def x := document [transfer]
def past := packets [transfer]
def no := msg x .refused
theorem afterForty :
    (rest (project .author f past x)).units=60 ∧
    enter .author f past x=some (project .author f past x) ∧
    insist .author f past x .both .illustration=some false ∧
    insist .author f past {x with context:=stated.context} .both .illustration=some true ∧
    askAt [transfer] .accepted=some (0,false) ∧
    askAt [transfer] .refused=some (60,true) ∧
    askAt [transfer] .refused 60 .none .unknown=some (60,false) ∧
    askAt [transfer] .refused 60 .none .yes false=some (60,false) ∧
    askAt [transfer] .pending=none ∧
    askAt [transfer] .accepted 61=none ∧
    askAt [transfer] .accepted 19=some (41,false) ∧
    askAt [transfer 1 35] .accepted=some (5,false) ∧
    askAt [transfer 1 40 22] .accepted=some (40,false) ∧
    askAt [] .accepted=some (40,false) ∧
    askAt [] .accepted 60 (.revoked false false true)=some (0,false) ∧
    askAt [transfer] .accepted 60 .valid=some (0,false) ∧
    askAt [transfer] .refused 60 .valid=ask last .refused := by
  repeat' first | apply And.intro | rfl

def act (e : Item Message) (d:=Moment.mk 6 3) :=
  hear .author f past x d e true .yes

theorem tied :
    act no=some (60,true) ∧ act no ⟨6,2⟩=none ∧
    act {no with uid:=4}=none ∧ act {no with uid:=78}=none ∧
    act {no with time:=⟨6,2⟩}=none ∧
    act {no with what:={no.what with proposal:=initial}}=none ∧
    act {no with what:={no.what with byWhom:=68}}=none ∧
    askAt [transfer 2] .accepted=none ∧ askAt [transfer 4] .refused=none ∧
    askAt [transfer 1 41] .accepted=none ∧
    askAt [{transfer with uid:=1}] .accepted=none ∧
    askAt [{transfer with what:={transfer.what with giver:=67}}] .accepted=none ∧
    enter .author f past {x with historyKnown:=false}=none ∧
    enter .author f past {x with prior:=[transfer]}=none ∧
    enter .author f past {x with prior:=[initial]}=none ∧
    enter .author f past {x with prior:=[transfer,initial]}=none ∧
    enter .author f past {x with proposed:=(last 68).proposed}=none := by
  repeat' first | apply And.intro | rfl

def whereSeen (n : Nat) :=
  atVenue .explanation .all false (whereBy n) {x with terms:={x.terms with places:=[]}}
    .author f past ⟨6,3⟩ no true .yes

theorem location : whereSeen 2=some (60,true) ∧ whereSeen 19=none := by
  exact ⟨rfl,rfl⟩
end Dogma.Agency.Advance.Later.Checks
