import Dogma.SeriesEvery
import Dogma.SeriesDateTrials
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 40000
namespace Dogma.Repeat.Common.Series.Dates.Calendar.Trial
open Life Life.Ledger Revision Integrated Comparison Pair.Trials Series.Tests Dates.Tests

def long (i : Integrated.Request) :=
  let h := i.base.story
  {i with base:={i.base with story:={h with through:=some 3,raw:={h.raw with asOf:=3}}}}

def omitted :=
  long {history 1 [tick 4 (.paid 4 1 2 1),{tick 6 (.paid 1 4 2 1) with day:=3}] [⟨6,4,.refund⟩] with
    documents:=[⟨110,⟨4,2,1,4,2,1⟩⟩]}

def book (v : ElectionRule) : File := {agenda [4] with plan:={route.plan with election:=v}}
def probe (i : Input) :=
  match Public.allEvenings i with
  | .ok xs => (0,xs.length)
  | .error .input => (1,0)
  | .error (.day (.notHeld d)) => (2,d)
  | .error (.day (.noReading d)) => (3,d)
  | .error (.day (.journal d _)) => (4,d)
  | .error (.day (.series d _)) => (5,d)
  | .error (.day (.order d _)) => (6,d)

def test (v : ElectionRule) := probe ⟨omitted,book v,[],1⟩
def offer : ProposalCheck.Offer := ⟨6,.excess,.repeatRegress⟩
def allThree :=
  long (history 3 [tick 4 (.paid 4 1 2 1),{tick 5 (.paid 4 1 2 1) with day:=2},
    {tick 6 (.paid 4 1 2 1) with day:=3}] [])
def withOffer := {allThree with base:={allThree.base with offers:=[offer]}}
def timed (n : Nat) : Input := ⟨withOffer,agenda [4,5,6],[⟨offer,n⟩],1⟩

theorem branch :
    answer omitted (book .whenSilent) [1]=.accepted 1 ∧
    answer omitted (book .whenSilent) [1,2]=.notHeld 2 ∧
    test .whenSilent=(2,2) ∧ test .recorded=(0,1) ∧ test .fullDocument=(3,3) ∧
    probe ⟨omitted,book .whenSilent,[],3⟩=(1,0) ∧
    probe ⟨omitted,book .whenSilent,[],0⟩=(1,0) := by
  repeat' first | apply And.intro | rfl

theorem future :
    answer withOffer (agenda [4,5,6]) [1,2]=.errorAt 2 ∧
    answer allThree (agenda [4,5,6]) [1,2]=.accepted 1 ∧
    probe (timed 2)=(1,0) ∧ probe (timed 4)=(1,0) ∧
    probe (timed 3)=(0,1) ∧
    active (timed 3) 2=[] ∧ active (timed 3) 3=[offer] ∧
    probe {timed 3 with offers:=[⟨{offer with path:=.refund},3⟩]}=(1,0) ∧
    probe {timed 3 with offers:=[⟨{offer with source:=5},3⟩]}=(1,0) ∧
    probe {timed 3 with offers:=[]}=(1,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Common.Series.Dates.Calendar.Trial
