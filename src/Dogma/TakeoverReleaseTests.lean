import Dogma.TakeoverRelease
import Dogma.TakeoverTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace Dogma.Assumption.Takeover.Voice.Tests
open Takeover.Tests (a sign early now late)
open Cession.Archive (clock)
open Life.Transfer (AfterRefusal)

def afterProof : Moment := ⟨2,3⟩
def start : Moment := ⟨2,4⟩
def fixed := {a with clause:=.release}
def post := {fixed with delay:=some start}
def veto : Answer := ⟨fixed,.refuse,3,1,now,some late,afterProof⟩
def agree := {veto with intent:=.agree}
def act (xs : List Answer) (t:=late) (k:=afterProof) (a:=fixed) : File :=
  ⟨.originalParties,a,sign a now,⟨xs,.yes⟩,t,k⟩
def answerAt (xs : List Answer) (t:=late) (k:=afterProof)
    (v:=Reading.veto) (f:=AfterRefusal.residual) :=
  decideCase (act xs t k) .signature v f

theorem times :
    answerAt []=some .released ∧ answerAt [] late afterProof .assent=some .assentMissing ∧
    answerAt [veto] now=some .released ∧ answerAt [veto] late late=some .uncertain ∧
    answerAt [veto]=some .solidary ∧ answerAt [veto] late afterProof .assent=some .solidary ∧
    answerAt [veto] late afterProof .veto .cautious=some .retained ∧
    answerAt [veto] late afterProof .assent .cautious=some .retained ∧
    answerAt [agree] late afterProof .assent=some .released ∧
    answerAt [agree,veto]=some .conflict ∧ answerAt [veto,agree]=some .conflict ∧
    answerAt [veto] afterProof late=none ∧
    answerAt [{veto with sent:=⟨2,0⟩}]=some .released ∧
    answerAt [{veto with sent:=late}]=some .solidary ∧
    answerAt [{veto with delivered:=none}]=some .released ∧
    answerAt [{veto with delivered:=some early}]=none ∧
    answerAt [{veto with established:=now}]=none := by
  repeat' first | apply And.intro | rfl

def checkFile (x : File) := decideCase x .signature .veto .residual
def later (d : Moment) := act [{veto with text:=post}] d start post
theorem parties :
    answerAt [{veto with text:={fixed with ref:={fixed.ref with version:=5}}}]=some .released ∧
    answerAt [{veto with text:={fixed with subject:={fixed.subject with units:=90}}}]=some .released ∧
    answerAt [{veto with who:=2}]=some .released ∧
    answerAt [{veto with addressee:=2}]=some .released ∧
    checkFile {act [veto] with signed:=[⟨fixed,1,now⟩]}=none ∧
    checkFile {act [veto] with signed:=⟨fixed,3,now⟩::sign fixed now}=none ∧
    checkFile {act [veto] with signed:=sign a now}=none ∧
    checkFile {act [] with mail:=⟨[],.unknown⟩}=some .uncertain ∧
    checkFile {act [] with mail:=⟨[],.conflict⟩}=some .conflict ∧
    checkFile (later afterProof)=none ∧ checkFile (later start)=some .solidary ∧
    decideCase (later start) .effect .veto .residual=some .released ∧
    decideCase (later start) .effect .assent .residual=some .assentMissing := by
  repeat' first | apply And.intro | rfl

def original (b : Text) (t k : Moment) (m:=veto) :=
  let msg : Obligations.DebtAssumption.Message Key Person :=
    ⟨m.text.ref,.declineRelease,m.who,m.addressee,clock m.sent,
      .received (clock late),clock m.established⟩
  let input : Record :=
    { completeThrough:=clock k,assents:=signatures b (sign b now),messages:=[msg] }
  let r := (pact b).decide input (clock t) (clock k)
  r.toOption.map fun y => (y.mode,y.releaseDeclined)

theorem prior :
    original fixed now afterProof=some (.replacement,false) ∧
    original fixed late late=none ∧ original fixed late afterProof=some (.solidary,true) ∧
    original fixed late afterProof {veto with addressee:=2}=some (.replacement,false) ∧
    original post afterProof start {veto with text:=post}=some (.originalOnly,false) ∧
    original post start start {veto with text:=post}=some (.solidary,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Voice.Tests
