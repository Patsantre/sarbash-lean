import Dogma.DebtRegistration
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 15500
namespace Dogma.Assumption.Formal.Paperwork.Tests
open Obligations.ClaimTransfer.Formality
open Obligations.DebtAssumption (Signers)
open Assumption.Trials (two original gathered late)
def a : Takeover.Text := ⟨two.ref,original,⟨true,true,true⟩,.ordinary,none⟩
def file (l : Level) (m : Medium) (s:=Signers.debtors) : Folder :=
  let r : Draft := ⟨a,s⟩
  let tag : Reference Key Person := ⟨17,91,first r,7,some [21]⟩
  ⟨original,r,⟨2,0⟩,⟨10,0⟩,⟨8,0⟩,⟨9,0⟩,.deal l true,
    ⟨r,(deal r).participants,⟨tag,⟨2,0⟩,⟨3,1⟩,m⟩⟩⟩
def plain := file .written (.paper true)
def higher := file .written (.notarized true true)
def tooLow := file .notarial (.notarized true false)
def full := file .notarial (.notarized true true) .three
def come := file .written (.paper true) .creditorAndIncoming
def edit := {plain.draft with text:={a with ref:={a.ref with version:=5}}}
def vote (x : Folder) (ps : List Person) :=
  standard {x with evidence:={x.evidence with assent:=ps}} .minimum

theorem levels :
    standard higher .minimum=some true ∧ standard higher .identical=some false ∧
    standard tooLow .minimum=some false ∧ standard tooLow .identical=some false ∧
    transaction higher=.ok ⟨.written,.notarial,.compliant,false⟩ ∧
    transaction tooLow=.ok ⟨.notarial,.written,.invalid,false⟩ ∧
    vote plain [6,7]=some true ∧ vote plain [1,7]=none ∧
    vote come [1,7]=some true ∧ vote come [6,7]=none ∧
    vote full [6,7]=none ∧ vote full [1,7,6]=some true ∧
    standard {plain with evidence:={plain.evidence with draft:=edit}} .minimum=none ∧
    standard {plain with source:={original with units:=99}} .minimum=none ∧
    standard {plain with origin:=.unknown} .minimum=none ∧
    standard {plain with cut:=⟨3,0⟩,seen:=⟨3,0⟩} .minimum=none ∧
    standard {plain with cut:=⟨3,0⟩,seen:=⟨3,1⟩} .minimum=some true := by
  repeat' first | apply And.intro | rfl

def noted : Note := ⟨plain.draft,⟨plain.evidence.page.ref,19,.registered,⟨8,0⟩⟩⟩
def index (ns : List Note) : Index := ⟨original,⟨some 19,none,.ordinary⟩,ns,.yes⟩
def checkEntry (x : Index) (b:=Knowledge.neitherKnewNorShouldKnow) (v:=Cession.Form.When.required) :=
  present plain x v b
def single (e : RegistryEntry Key Person) := checkEntry (index [⟨plain.draft,e⟩])
def exempt (p : Publicity Key) :=
  checkEntry {index [] with rule:=⟨some 19,none,p⟩}
theorem records :
    checkEntry (index [])=some (some 19,.ok .protectedThirdParty) ∧
    checkEntry (index [noted])=some (some 19,.ok .registered) ∧
    checkEntry (index [{noted with draft:=edit}])=checkEntry (index []) ∧
    single {noted.act with time:=⟨8,1⟩}=checkEntry (index []) ∧
    single {noted.act with kind:=.application}=checkEntry (index []) ∧
    single {noted.act with ref:={noted.act.ref with rights:=some [22]}}=checkEntry (index []) ∧
    single {noted.act with time:=⟨1,9⟩}=some (some 19,.error .chronology) ∧
    checkEntry (index []) .knewOrShouldKnow=some (some 19,.ok .informedThirdParty) ∧
    checkEntry (index []) .unresolved=some (some 19,.ok .knowledgeEvidence) ∧
    checkEntry (index []) .unresolved .happened=some (none,.ok .registrationNotRequired) ∧
    checkEntry {index [noted] with complete:=.unknown}=none ∧
    exempt .exempt=some (none,.ok .registrationNotRequired) ∧
    exempt (.differentRegistry 18)=some (some 18,.ok .protectedThirdParty) ∧
    exempt .specialRule=none := by
  repeat' first | apply And.intro | rfl

def old (x : Folder) (b : Index) (c : Bool) :=
  let r := deal x.draft
  let k := if c then late r 3 else gathered r 2
  let y : Obligations.DebtAssumption.Form Key Person :=
    ⟨r.ref,facts x b b.rule.needed,fun _ => some x.evidence.assent⟩
  r.registration {k with form:=some y} 8 ⟨8,0⟩ ⟨9,0⟩ .neitherKnewNorShouldKnow

theorem actual :
    old plain (index [noted]) true=.ok .registered ∧
    old plain (index []) true=.ok .protectedThirdParty ∧
    old plain (index [noted]) false=.ok .noTransfer ∧
    old tooLow (index [noted]) true=.ok .noTransfer ∧
    old higher (index [noted]) true=.ok .registered ∧
    old plain (index [{noted with draft:=edit}]) true=.ok .protectedThirdParty := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Formal.Paperwork.Tests
