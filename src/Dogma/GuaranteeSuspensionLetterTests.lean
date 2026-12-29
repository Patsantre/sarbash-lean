import Dogma.GuaranteeSuspensionLetter
import Dogma.GuaranteePauseFileTests
set_option autoImplicit false
set_option maxHeartbeats 7100000
namespace Dogma.Guarantee.Pause.Docket.Advice.Example
open Docket.Example
def hearing : Decision := ⟨{x with signs:=[Docket.Example.document,Docket.Example.event]},[Docket.Example.document,Docket.Example.event]⟩
def tell (d : Decision) (p : Person) (time : Moment) : Notice :=
  ⟨5,8,d.file.start,3,p,reasons d,d.file.duration,some time⟩
def atOnce := Moment.mk 11 3
def limit := Moment.mk 11 5
def principal := tell hearing 2 ⟨11,4⟩
def holder := tell hearing 1 limit
def both (m : Notice) := review hearing ⟨12,1⟩ (some limit) [principal,m]

theorem parties :
    both holder=some .prompt ∧ both {holder with grounds:=holder.grounds.reverse}=some .prompt ∧
    both {holder with recipient:=2}=some .late ∧
    both {holder with sender:=2}=some .late ∧
    both {holder with doc:=6}=some .late ∧ both {holder with request:=7}=some .late ∧
    both {holder with days:=6}=some .late ∧
    both {holder with grounds:=[(Docket.Example.event.topic,false)]}=some .late ∧
    both {holder with grounds:=[(Docket.Example.event.topic,false),(Docket.Example.document.topic,true)]}=some .late ∧
    both {holder with taken:=⟨11,2⟩}=some .late ∧
    both {holder with delivered:=none}=some .late ∧
    both {holder with delivered:=some ⟨11,6⟩}=some .late := by
  repeat' first | apply And.intro | rfl

def wrong := {Docket.Example.event with reasonable:=some false}
def failed : Decision := ⟨sample wrong,[wrong]⟩
def atIssue := [tell failed 1 atOnce,tell failed 2 atOnce]

theorem independent :
    review hearing ⟨11,4⟩ (some limit) [holder,principal]=some .waiting ∧
    review hearing limit (some limit) [holder,principal]=some .prompt ∧
    review hearing limit none [holder,principal]=some .unclear ∧
    review hearing limit (some ⟨11,2⟩) [holder,principal]=none ∧
    review hearing ⟨11,2⟩ (some limit) [holder,principal]=none ∧
    assess failed.file=some (.no,100) ∧ review failed atOnce none atIssue=some .prompt ∧
    review failed ⟨12,1⟩ (some limit) []=some .late ∧
    review {hearing with invoked:=[Docket.Example.accepted]} limit (some limit) [holder,principal]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Pause.Docket.Advice.Example
