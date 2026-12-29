import Dogma.FilingByObject
import Dogma.GeneralEndTests
import Dogma.JoinedCoverTests
import Dogma.AfterPetitionTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
namespace Dogma.Personal.End.General.Filing.Trial
open General.Tests (endAt secured)
open Windup.Tests (petition)

def closing (o : Object) := {endAt with record:={endAt.record with
  obligation:={secured.original with object:=o}, settled:=[]}}
def bond (o : Object) := {secured with original:=(closing o).record.obligation}
def read (o : Object) (ds : List Demand) (v : Reading := {}) :=
  docket (bond o) (closing o) v ds
def d := {Windup.Tests.petition 1 with hi:=10}

theorem anyObject (o : Object) :
    read o [d]=some (10,true) ∧ read o []=some (10,false) ∧
    read o [{d with target:=7}]=some (10,false) ∧
    read o [{d with warranty:=13}]=some (10,false) ∧
    read o [{d with lo:=10,hi:=11}]=some (10,false) ∧
    read o [Windup.Tests.petition 2]=some (10,false) ∧
    read o [Windup.Tests.petition 2] {concurrentFirst:=true}=some (10,true) ∧
    read o [Windup.Tests.petition 3]=some (10,false) ∧
    read o [Windup.Tests.late]=some (10,false) ∧
    read o [Windup.Tests.late] {letter:=true}=some (10,true) := by
  have k : matchesCase (bond o) (closing o) := by
    refine ⟨rfl,?_,rfl⟩
    exact (show Other.linked (bond (.thing 12)).original (bond (.thing 12)).surety
      (closing (.thing 12)).record.entry.when from by decide)
  simp only [read,docket,if_pos k]
  repeat' first | apply And.intro | rfl

def things := closing (.thing 12)
def goods := bond (.thing 12)

theorem noPrice :
    read (.thing 12) [d]=some (10,true) ∧
    evaluate goods {} [d] (.closure things)=none ∧
    evaluate (bond (.money 1)) {} [d] (.closure (closing (.money 1)))=some (10,10) ∧
    docket goods {things with noSuccessor:=.unknown} {} [d]=none ∧
    docket goods (closing (.money 1)) {} [d]=none := by
  repeat' first | apply And.intro | rfl

def supplementary (pos : Nat) : Joined.Payments.File :=
  let f := Joined.Payments.Backstop.Tests.before.original
  ⟨{f with court:={f.court with filed:=Joined.Story.step pos}},[Joined.Payments.Trial.extra 11 7]⟩
def states (pos : Nat) := (Joined.Payments.AfterPetition.evaluate (supplementary pos) (.filed 0) none).rows.map fun d => (d.journal.final.openDebt,d.preserved,d.broad)

theorem laterPayment :
    (Joined.Payments.evaluate (supplementary 10)).refusal=some
      (.badRows [Joined.Payments.Trial.extra 11 7]) ∧
    states 10=[(33,33,33),(33,25,25),(33,33,33),(33,25,25),(33,33,33),(33,25,25)] ∧
    states 12=states 10 := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.End.General.Filing.Trial
