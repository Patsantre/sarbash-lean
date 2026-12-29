import Dogma.DebtRegistrationView
import Dogma.DebtFormTests
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 18000
namespace Dogma.Assumption.Formal.Paperwork.Tests
open Assumption.Trials (gathered late)
open Obligations.ClaimTransfer.Formality
def thenAt := {plain with cut:=⟨7,9⟩}
def altered := {plain with evidence:={plain.evidence with draft:=edit}}
def broad (v : Option (List Key)) :=
  let p := plain.evidence.page
  {plain with evidence:={plain.evidence with page:={p with ref:={p.ref with rights:=v}}}}
def withKeys (v : Option (List Key)) :=
  index [{noted with act:={noted.act with ref:={noted.act.ref with rights:=v}}}]
def actualAt (x : Folder) (ns:=index [noted]) (c:=true) (m:=Detail.listed)
    (third:=8) :=
  let r := deal x.draft
  let b := if c then late r 3 else gathered r 2
  test x ns .required b m third .neitherKnewNorShouldKnow

theorem timing :
    old thenAt (index [noted]) true=.ok .registered ∧
    actualAt thenAt=some (some 19,.ok .protectedThirdParty) ∧
    actualAt plain=some (some 19,.ok .registered) ∧
    old altered (index [noted]) true=.ok .registered ∧ actualAt altered=none ∧
    actualAt plain (index [noted]) false=some (some 19,.ok .noTransfer) ∧
    actualAt tooLow=some (some 19,.ok .noTransfer) ∧
    actualAt higher=some (some 19,.ok .registered) ∧
    actualAt plain (index [noted]) true .listed 1=some (some 19,.error .scope) ∧
    actualAt plain (index [{noted with draft:=edit}])=some (some 19,.ok .protectedThirdParty) ∧
    actualAt plain (index [{noted with act:={noted.act with time:=⟨1,9⟩}}])=
       some (some 19,.error (.form .chronology)) := by
  repeat' first | apply And.intro | rfl

theorem specificity :
    actualAt (broad none) (withKeys none) true .general=some (some 19,.ok .registered) ∧
    actualAt (broad none)=none ∧ actualAt plain (withKeys none)=none ∧
    actualAt (broad (some [22]))=none ∧
    actualAt plain (withKeys (some [22]))=some (some 19,.ok .protectedThirdParty) ∧
    actualAt (broad (some [22,21])) (withKeys (some [21,23]))=some (some 19,.ok .registered) ∧
    actualAt thenAt (withKeys none)=some (some 19,.ok .protectedThirdParty) ∧
    actualAt plain {index [noted] with complete:=.unknown}=none ∧
    actualAt {plain with origin:=.unknown}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Formal.Paperwork.Tests
