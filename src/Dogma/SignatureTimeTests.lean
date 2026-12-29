import Dogma.RankedDateTests
set_option autoImplicit false
namespace Dogma.Priority.Date.Signature
open Third.Contractual Tests
def checked (t : Moment) :=
  dates {guaranteed with basis:=.contract {papers with cut:=t} noneFound} .receipt
def prior := {ask surety with time:=⟨1,0⟩,uid:=11}
def withNotice (a : Item DemandTime.Call) :=
  dates {guaranteed with requests:=[a,ask surety]} .receipt

theorem signedAt :
    checked ⟨2,0⟩=none ∧ checked ⟨2,1⟩=some [12] ∧ checked ⟨3,0⟩=some [12] ∧
    checked ⟨4,1⟩=some [12] ∧ checked ⟨16,2⟩=some [12] ∧
    withNotice prior=none ∧
    withNotice {prior with deal:=9}=some [12] ∧
    withNotice {prior with what:={prior.what with key:=3}}=some [12] ∧
    withNotice {prior with what:={prior.what with byWhom:=21}}=some [12] ∧
    withNotice {prior with what:={prior.what with toWhom:=31}}=some [12] ∧
    dates {broken with horizon:=⟨1,0⟩} .receipt=none ∧
    dates {guaranteed with horizon:=⟨2,0⟩} .presentation=none := by
  repeat' first | apply And.intro | rfl

def proposal (f : File) (u : Nat) :=
  let e := offer f.claim 12
  finalDay f .receipt {e with act:={e.act with uid:=u}}

theorem separated :
    proposal guaranteed 2=none ∧ proposal guaranteed 1=none ∧
    proposal guaranteed 33=none ∧ proposal guaranteed 34=some true ∧
    proposal broken 1=none ∧ proposal broken 33=none ∧ proposal broken 2=some true ∧
    proposal {broken with requests:=[ask repair,later repair]} 34=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Priority.Date.Signature
