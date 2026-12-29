import Dogma.SecondaryTried
import Dogma.SecondDemandTests
set_option autoImplicit false
set_option maxHeartbeats 9400000
namespace Dogma.Secondary.Means.Instant.Presentation.Tried.Tests
open Dogma.Secondary.Trials Test

def witness (atTime : Moment := ⟨6,1⟩) (funds := 0) : File :=
  ⟨33,bank funds atTime,{empty with time:=atTime},.noFunds⟩
def path (contra : Bool) : Choice := ⟨⟨true,contra,false,false⟩,true⟩
def viewOne (n : Nat) (a : Docket) (i := witness) (contra := false)
    (how : Means.Reading := .uncovered) :=
  (explain {treatment:=how} a (send n) i (path contra)).map fun r =>
    (r.aggregate,r.first.booked.principalLeft,r.second.booked.principalLeft,
     r.second.canOffset,r.second.canDebit,r.second.booked.cash)
def askBank (n : Nat) (i := witness) :=
  viewOne 100 (item n noOther) i

theorem bankAnswer :
    askBank 0=some (.yes,100,100,0,0,0) ∧
    askBank 100=some (.no,100,100,0,100,0) ∧
    viewOne 40 (moved 60)=some (.yes,100,40,0,0,60) ∧
    viewOne 41 (moved 60)=some (.no,100,40,0,0,60) ∧
    viewOne 1 (item 0) witness true=some (.no,100,100,100,0,0) ∧
    viewOne 1 (item 0) witness false=none ∧
    viewOne 1 (item 0 noOther) witness true=none ∧
    viewOne 1 (item 0 {facts with otherRight:=.unknown}) witness true=
      some (.unknown,100,100,100,0,0) ∧
    viewOne 1 (item 0 {facts with otherRight:=.unknown}) witness false=
      some (.unknown,100,100,0,0,0) := by
  repeat' first | apply And.intro | rfl

def altered (f : Instruction → Instruction) :=
  {witness with instruction:=f witness.instruction}

theorem evidence :
    inspect (send 100) (item 0 noOther)=some .yes ∧
    askBank 0 (altered fun x => {x with accepted:=false})=none ∧
    askBank 0 (altered fun x => {x with transferred:=1})=none ∧
    askBank 0 (altered fun x => {x with account:=67})=none ∧
    askBank 0 (altered fun x => {x with creditor:=3})=none ∧
    askBank 0 (altered fun x => {x with debt:=8})=none ∧
    askBank 0 (altered fun x => {x with presented:=20})=none ∧
    askBank 0 {witness with reason:=.technical}=none ∧
    askBank 0 {witness with reason:=.unidentified}=none ∧
    askBank 0 {witness with uid:=8}=none ∧ askBank 0 (witness cut)=none ∧
    askBank 0 (witness ⟨6,1⟩ 1)=none ∧ viewOne 1 (moved 60) (witness ⟨6,4⟩)=none ∧
    viewOne 1 (moved 60) {witness with uid:=14}=none := by
  repeat' first | apply And.intro | rfl

def treatment (n : Nat) (v : Means.Reading) :=
  (viewOne n (item 40 noOther) witness false v).map Prod.fst

theorem portions :
    treatment 60 .uncovered=some .yes ∧ treatment 61 .uncovered=some .no ∧
    treatment 1 .exhaust=some .no ∧ treatment 100 .complete=some .yes ∧
    treatment 101 .complete=none ∧
    examine {treatment:=.complete} (item 40 noOther) (send 101)=some .no := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Presentation.Tried.Tests
