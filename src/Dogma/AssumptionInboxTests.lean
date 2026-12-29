import Dogma.AssumptionInbox
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Assumption.Inbox.Tests
open Obligations.DebtAssumption Assumption.Trials Wills.Tests
open Cession.Archive (clock)

def grant : Mandate := ⟨44,17,21,1,6,some [7],⟨1,0⟩,none,true⟩
def contrary := (revoked true).withdrawals
def bound := Consent.bound grant contrary
def now : Moment := ⟨8,0⟩
def about5 := letter 5
def earlier := {(letter 4) with sent:=⟨3,5⟩,established:=⟨10,0⟩}
def later := {(letter 7) with sent:=⟨6,0⟩,established:=⟨10,0⟩}
def what (xs : List Letter) (seen := now) (c := bound) (t := now) :=
  answer two pair t seen c xs

theorem twoMessages :
    what [about5]=some (.changed ⟨5,0⟩) ∧
    what [about5,later]=some (.changed ⟨5,0⟩) ∧
    what [earlier,about5]=some .unknown ∧
    what [about5,earlier] ⟨10,0⟩=some (.changed ⟨4,0⟩) ∧
    what [earlier,about5] ⟨10,0⟩=some (.changed ⟨4,0⟩) ∧
    what [{earlier with recipient:=6},about5]=some (.changed ⟨5,0⟩) ∧
    what [{earlier with ref:={two.ref with version:=5}},about5]=some (.changed ⟨5,0⟩) ∧
    what [{earlier with sent:=day 3}] ⟨10,0⟩=some .wait ∧
    what [{earlier with sent:=day 4}] ⟨10,0⟩=some (.changed ⟨4,0⟩) ∧
    what [{about5 with sent:=⟨5,1⟩}]=some .impossibleDates ∧
    what [about5] now bound ⟨4,9⟩=some .wait ∧
    what [about5] now bound ⟨5,0⟩=some (.changed ⟨5,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem priorScope :
    what []=some .wait ∧
    what [about5] now .missing=some .void ∧
    what [about5] now .unknown=some .unknown ∧
    what [about5] now (.bound {grant with eligible:=some [8]} [])=some .unknown ∧
    what [about5] now (.bound {grant with eligible:=none} [])=some (.changed ⟨5,0⟩) ∧
    what [about5] now (.bound {grant with debt:=25} [])=some .unknown ∧
    what [about5] now (.bound {grant with creditor:=3} [])=some .unknown ∧
    what [about5] now (.bound {grant with through:=some ⟨3,3⟩} [])=some .unknown ∧
    what [about5] now (.bound {grant with through:=some ⟨3,4⟩} [])=some (.changed ⟨5,0⟩) ∧
    what [about5] now (.bound {grant with effective:=⟨3,4⟩} [])=some .unknown ∧
    what [about5] now (.bound {grant with contractuallyBinding:=false} contrary)=some .unknown ∧
    answer two (vote 1 2::pair) now now .missing []=none := by
  repeat' first | apply And.intro | rfl

def toPrevious (l : Letter) : Message Key Person :=
  ⟨l.ref,.completedTransfer,l.sender,l.recipient,clock l.sent,
    (l.delivered.map fun d => Obligations.IndependentGuarantee.Presentation.Delivery.received (clock d)).getD .notDelivered,
    clock l.established⟩
def oldAnswer (xs : List Letter) (seen := now) :=
  two.decide {completeThrough:=⟨10,0⟩,assents:=pair,advance:=[grant],messages:=xs.map toPrevious,withdrawals:=contrary} (clock now) (clock seen)

theorem oldResult :
    (oldAnswer [about5,later]).toOption.bind Decision.effective=some ⟨5,0⟩ ∧
    oldAnswer [earlier,about5]=.error .delivery ∧
    (oldAnswer [about5,earlier] ⟨10,0⟩).toOption.bind Decision.effective=some ⟨4,0⟩ ∧
    (oldAnswer [{earlier with ref:={two.ref with version:=5}},about5]).toOption.bind Decision.effective=some ⟨5,0⟩ ∧
    (oldAnswer [{earlier with sent:=day 3}] ⟨10,0⟩).toOption.map Decision.finding=some .awaitingNotice := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Inbox.Tests
