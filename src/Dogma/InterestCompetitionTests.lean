import Dogma.InterestCompetition
import Dogma.InterestWindowTests
set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 30000
namespace Dogma.Overdue.Period.Competition.Tests
open Overlap (Fine Clause Rule Plea Why)
open Overdue.Period.Tests (hold yearly one transfer)
def t := incident hold .missing
def f : Fine := ⟨t,.clause 31,.yes,300⟩
def special (e : Overlap.Exception) : Clause := ⟨t,.clause 32,.yes,e⟩
def file : File := ⟨hold,.missing,hold.asOf,[],none,some f⟩
def say (n : Nat) (a : Injury.Selection.Phase) (r : Overlap.Right) : Item Plea :=
  ⟨n,1,⟨3,n⟩,⟨t,5,a,r,⟨3,n⟩,.yes⟩⟩
def request := say 12 .filed .penalty
def paid := say 13 .collected .interest
def asking := {file with history:=[request,paid],exception:=some (special .choose)}
def result (x : File) (p := yearly) (v := Injury.Selection.Lock.request) :=
  (resolve x v Trials.responsible p 365 (fun _ => 365)).map fun xs =>
    xs.map (fun e => (e.rule,e.total))
def penalty (f : Fine) := {file with sanction:=some f}

theorem sameAmount :
    result file=some [(.penalty,some (0,300))] ∧
    result file one=some [(.penalty,some (0,300))] ∧
    result (penalty {f with amount:=0})=some [(.penalty,some (0,0))] ∧
    result (penalty {f with event:={t with id:=23}})=some [(.interest,some (300,0))] ∧
    result {file with kind:=.defective}=some [(.interest,some (300,0))] ∧
    result {file with kind:=.forbidden}=none ∧
    result (penalty {f with source:=.law 31})=some [(.openIssue,none)] ∧
    result (penalty {f with effective:=.unknown}) one=
      some [(.interest,none),(.penalty,some (0,300))] ∧
    result (penalty {f with effective:=.conflict})=none := by
  repeat' first | apply And.intro | rfl

theorem explicit :
    result {file with exception:=some (special .keepInterest)}=some [(.interest,some (300,0))] ∧
    result {file with exception:=some {special .add with kind:=.law 32}}=
      some [(.both,some (300,300))] ∧
    result asking=some [(.penalty,some (0,300))] ∧
    result asking yearly .recovery=some [(.interest,some (300,0))] ∧
    result {asking with cutoff:=⟨4,2⟩}=none ∧
    result {asking with history:=[{request with uid:=21}]}=none ∧
    result {asking with history:=[{request with uid:=22}]}=none ∧
    result {asking with cause:=transfer hold {Trials.remittance 5 4 1 300 with uid:=12}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Competition.Tests
