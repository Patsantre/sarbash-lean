import Dogma.ReadingReceiptTests
import Dogma.ReadingPort
set_option autoImplicit false
set_option maxHeartbeats 9800000
namespace Dogma.Repeat.Pathway.Cash.Replay.Check
open Life Life.Ledger Mixed Revision Integrated Common
set_option maxRecDepth 30000
open Pathway.Tests Pilot
def marked (n : Nat) (a : Path := .repeatRegress) (s := 4) :=
  let i := ignorant
  let x := i.base.story
  let y := {x.rules with reimbursements:=[⟨n,s,a⟩]}
  {i with base:={i.base with story:={x with rules:=y}}}

inductive State where
  | stopped (atId : Nat) (why : Refusal)
  | notCash
  | tooLate
  | failed
  | events
  | receipts
  | passed (ids : List Nat) (marks : List Model.Recourse)
  deriving DecidableEq, Repr

def answerFor (v : Attempt) :=
  match v.answer with
  | .problem f => State.stopped f.step.id f.reason
  | .proposed _ (.ok z) => .passed (z.history.map Event.id) (z.money.map FilingReview.Receipt.mark)
  | .proposed _ (.error .notPayments) => .notCash
  | .proposed _ (.error .outsideDate) => .tooLate
  | .proposed _ (.error (.rejected _)) => .failed
  | .proposed _ (.error .differentEvents) => .events
  | .proposed _ (.error .differentReceipts) => .receipts

def replayFor (i : Integrated.Request) (rs : List Step) (t := Moment.mk 4 10) :=
  (run i quiet t receiptOnly rs).map fun vs => vs.map answerFor
def seven := {receive with id:=7}
def more := {receive with id:=7,atTime:=⟨4,8⟩}
def other (n : Option Bool) :=
  (run (dossier (some false) n) quiet ⟨4,10⟩ {receiptOnly with notice:=letter} [one]).map
    fun vs => vs.map answerFor

def oneRow (n : Nat) (a : Path) : Option (List State) :=
  some [.passed [1,2,3,4,n] [⟨n,4,a⟩]]
def twoRows (a : Path) : Option (List State) :=
  some [.passed [1,2,3,4,5,7] [⟨5,4,a⟩,⟨7,4,a⟩]]

theorem reservedAndUnrelated :
    (Integrated.evaluate (marked 5) strict).toOption.isSome=true ∧
    replayFor (marked 5) [receive]=some [.stopped 5 .notLinked] ∧
    replayFor (marked 5 .refund) [receive]=some [.stopped 5 .notLinked] ∧
    replayFor (marked 6 .refund 5) [receive]=some [.stopped 5 .notLinked] ∧
    replayFor (marked 5) [seven]=oneRow 7 .refund ∧
    replayFor (marked 6) [receive]=oneRow 5 .refund :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem carried :
    replayFor ignorant [receive]=oneRow 5 .refund ∧
    replayFor ignorant [one]=oneRow 5 .repeatRegress ∧
    replayFor baseCase [one,oneMore]=twoRows .repeatRegress ∧
    replayFor baseCase [receive,more]=twoRows .refund ∧
    replayFor ignorant [one,oneMore]=some [.stopped 7 .excess] ∧
    replayFor ignorant [choose,one]=some [.notCash] ∧
    replayFor ignorant [{receive with atTime:=⟨5,0⟩}] ⟨5,1⟩=some [.tooLate] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rulesDiffer :
    other (some false)=oneRow 5 .repeatRegress ∧
    other (some true)=some [.failed] ∧
    other none=some [.failed,.failed] :=
  ⟨rfl,rfl,rfl⟩
end Dogma.Repeat.Pathway.Cash.Replay.Check
