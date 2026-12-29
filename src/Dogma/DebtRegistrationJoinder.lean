import Dogma.DebtRegistrationMembers
import Dogma.DebtRegistrationExamples
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000
namespace Dogma.Assumption.Formal.Paperwork.Tests
open Obligations.ClaimTransfer.Formality
open Assumption.Trials (gathered late)
open Cession.Archive (clock)
def clause : Draft := {come.draft with text:={come.draft.text with clause:=.subsidiary}}
def joined : Folder := {come with draft:=clause,evidence:={come.evidence with draft:=clause}}
def registered (x : Folder) := index [⟨x.draft,{noted.act with ref:=x.evidence.page.ref}⟩]
def compare (x : Folder) (r : Record) :=
  test x (registered x) .required r .listed 8 .neitherKnewNorShouldKnow
def signed (x : Folder) := gathered (deal x.draft) 2
def join (x : Folder) (i : Person) (t : Moment) (version:=4) : Record :=
  let r := signed x
  {r with assents:=⟨{x.draft.text.ref with version},i,clock t⟩::r.assents}
def six (t : Moment) (ver:=4) := compare joined (join joined 6 t ver)
def previous (t : Moment) := office joined (registered joined) (some 19)
  (join joined 6 t) 8 .neitherKnewNorShouldKnow
def whenSigned (t : Moment) :=
  let y:=clause.text
  Takeover.effective .originalParties y [⟨y,1,⟨2,0⟩⟩,⟨y,7,⟨2,0⟩⟩,⟨y,6,t⟩] joined.cut

theorem newParty :
    previous ⟨3,2⟩=.ok .registered ∧
    whenSigned ⟨3,2⟩=none ∧ six ⟨3,2⟩=none ∧
    whenSigned ⟨8,0⟩=none ∧ six ⟨8,0⟩=none ∧
    whenSigned ⟨8,1⟩=some ⟨2,0⟩ ∧ six ⟨8,1⟩=some (some 19,.ok .registered) ∧
    six ⟨3,2⟩ 5=some (some 19,.ok .registered) ∧
    compare joined (join joined 7 ⟨3,2⟩)=some (some 19,.ok .registered) ∧
    compare joined (join joined 8 ⟨3,2⟩)=none ∧
    compare joined (gathered (deal clause) 1)=none ∧
    compare joined (gathered (deal clause) 3)=none := by
  repeat' first | apply And.intro | rfl

theorem parties :
    compare plain (signed plain)=some (some 19,.ok .noTransfer) ∧
    compare plain (late (deal plain.draft) 3)=some (some 19,.ok .registered) ∧
    compare plain (join plain 1 ⟨3,2⟩)=none ∧
    compare come (signed come)=some (some 19,.ok .registered) ∧
    compare full (signed full)=some (some 19,.ok .registered) ∧
    compare full (signed come)=none ∧
    compare full (join full 8 ⟨5,1⟩)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Formal.Paperwork.Tests
