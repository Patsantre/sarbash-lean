import Dogma.NotifierFacts
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Assumption.Inbox.Notifier.Trials
open Assumption.Trials Wills.Tests
open Clause.Examples (both)

def cal (n : Nat) : Moment := ⟨n,0⟩
def third := {letter 6 with sender:=8,sent:=⟨4,2⟩,established:=⟨8,0⟩}
def power : Power := ⟨two.ref,7,8,⟨3,0⟩,⟨4,2⟩⟩
def proven (r : Rule) (xs : List Letter) (seen := cal 8) (t := cal 7) :=
  read r two pair t seen both xs
def happened (r : Rule) (xs : List Letter) (t := cal 7) :=
  events r two pair t both xs

theorem critical :
    Clause.consider two pair (cal 7) (cal 8) both [] [third]=some .wait ∧
    proven .wording [third]=some (.changed (cal 6)) ∧
    proven .parties [third]=some .wait ∧
    proven .parties [{third with sender:=7}]=some (.changed (cal 6)) ∧
    proven (.authorised [power]) [third]=some (.changed (cal 6)) ∧
    proven (.authorised [{power with lastDate:=⟨4,1⟩}]) [third]=some .wait ∧
    proven (.authorised [{power with principal:=1}]) [third]=some .wait ∧
    proven (.authorised [{power with reference:={two.ref with version:=5}}]) [third]=some .wait := by
  repeat' first | apply And.intro | rfl

theorem proofTime (r : Rule) :
    let x := {third with sender:=7}
    happened r [x] ⟨5,9⟩=some none ∧ happened r [x] (cal 6)=some (some (cal 6)) ∧
    proven r [x] (cal 7)=some .unknown ∧ proven r [x] ⟨7,9⟩=some .unknown ∧
    proven r [x]=some (.changed (cal 6)) ∧
    proven r [{x with delivered:=none}]=some .wait := by
  cases r <;> repeat' first | apply And.intro | rfl

def other := {letter 7 with sent:=⟨6,1⟩}
theorem order :
    proven .wording [other,third] (cal 7)=some .unknown ∧
    proven .wording [other,third]=some (.changed (cal 6)) ∧
    proven .wording [third,other]=some (.changed (cal 6)) ∧
    proven .parties [other,third] (cal 7)=some (.changed (cal 7)) ∧
    proven .wording [third,{other with established:=cal 9}]=some (.changed (cal 6)) ∧
    proven .wording [third,{other with established:=cal 9,sent:=⟨5,9⟩}]=some .unknown := by
  repeat' first | apply And.intro | rfl

theorem address :
    proven .wording [{third with recipient:=6}]=some .wait ∧
    proven .wording [{third with ref:={two.ref with incoming:=8}}]=some .wait ∧
    proven .wording [{third with ref:={two.ref with debt:=22}}]=some .wait ∧
    proven .wording [{third with sent:=⟨3,0⟩}]=some .wait ∧
    proven .wording [{third with delivered:=some (cal 9)}]=some .impossibleDates ∧
    proven .wording [{third with established:=cal 5}]=some .impossibleDates := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Inbox.Notifier.Trials
