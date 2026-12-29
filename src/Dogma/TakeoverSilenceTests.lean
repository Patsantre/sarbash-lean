import Dogma.TakeoverSilenceEffect
import Dogma.DebtRegistrationExamples



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Dogma.Assumption.Takeover.Silence.Tests
open Dogma.Assumption.Formal.Paperwork
open Dogma.Assumption.Formal.Paperwork.Tests (file actualAt)
open Obligations.ClaimTransfer.Formality (Medium Knowledge Level EntryKind)
open Obligations.DebtAssumption (Signers)
open Cession.Archive (clock)

def sheet (o : Object) (m : Dogma.Mode) (s:=Signers.debtors) : Folder :=
  let x := file .notarial (.notarized true true) s
  let b := {x.source with conduct:=m,object:=o,units:=1}
  let r := {x.draft with text:={x.draft.text with subject:=b}}
  {x with source:=b,draft:=r,evidence:={x.evidence with draft:=r}}

def packet (x : Folder) : Dossier :=
  let a := deal x.draft
  {doc:=x,book:=⟨x.source,⟨some 19,none,.ordinary⟩,[],.yes⟩,
   votes:=a.participants.map (fun p => ⟨x.draft.text,p,x.accepted⟩),
   messages:=if x.draft.parties=.debtors then [a.directConsent ⟨3,0⟩] else []}

def put (f : Dossier) (k:=19) (kind:=EntryKind.registered)
    (t : Moment:=⟨8,0⟩) (d:=f.doc.draft) : Dossier :=
  let e : Note := ⟨d,⟨f.doc.evidence.page.ref,k,kind,clock t⟩⟩
  {f with book:={f.book with entries:=[e]}}

def report (f : Dossier) := publication f 8 .neitherKnewNorShouldKnow
def info := packet (sheet (.information 13) .abstain)
def ban := packet (sheet (.shop 24 3) .abstain)
def full := put ban
def shifted : Bond := ⟨21,17,5,.agreement,7,1,.abstain,.shop 24 3,1⟩

theorem beforeAfter :
    standard info.doc .minimum=none ∧ actualAt info.doc info.book=none ∧
    standard (Flip.doc info.doc) .minimum=some true ∧
    transaction info.doc=.ok ⟨.notarial,.notarial,.compliant,false⟩ ∧
    form info.doc .minimum=some true ∧ form info.doc .identical=some true ∧
    report info=some (some 19,.ok .protectedThirdParty) ∧
    (redirect info).map (fun p => p.2.answer)=some ⟨1,7,.abstain,.information 13,1⟩ ∧
    report ban=some (some 19,.ok .protectedThirdParty) ∧
    redirect ban=some (⟨3,0⟩,shifted) := by
  repeat' first | apply And.intro | rfl

theorem fullChain :
    form full.doc .minimum=some true ∧ form full.doc .identical=some true ∧
    transaction full.doc=.ok ⟨.notarial,.notarial,.compliant,false⟩ ∧
    ruling full=some (.ok ⟨.transferred,.replacement,some ⟨2,0⟩,some ⟨3,0⟩,false⟩) ∧
    report full=some (some 19,.ok .registered) ∧
    redirect full=some (⟨3,0⟩,shifted) ∧
    duties full=some (.ok (none,some ⟨7,1,.refrain (.shop 24 3,1)⟩)) ∧
    duties (Flip.all full)=some (.ok (none,some ⟨7,1,.perform (.shop 24 3,1)⟩)) ∧
    redirect (Flip.all full)=some (⟨3,0⟩,{shifted with conduct:=.doAct}) := by
  repeat' first | apply And.intro | rfl

def other := put ban 18
def wrongKind := put ban 19 .application
def explicit18 := {other with book:={other.book with rule:=⟨some 19,none,.differentRegistry 18⟩}}

theorem books :
    report other=some (some 19,.ok .protectedThirdParty) ∧
    publication other 8 .knewOrShouldKnow=some (some 19,.ok .informedThirdParty) ∧
    report explicit18=some (some 18,.ok .registered) ∧
    report wrongKind=some (some 19,.ok .protectedThirdParty) ∧
    report (put ban 19 .orderToRegister)=report wrongKind ∧
    report (put ban 19 .registered ⟨8,1⟩)=report wrongKind ∧
    report (put ban 19 .registered ⟨1,9⟩)=some (some 19,.error (.form .chronology)) ∧
    report {full with reading:=.happened}=some (none,.ok .registrationNotRequired) ∧
    report {full with book:={full.book with rule:=⟨some 19,none,.exempt⟩}}=
      some (none,.ok .registrationNotRequired) ∧
    report {full with book:={full.book with rule:=⟨some 19,none,.specialRule⟩}}=none ∧
    redirect other=some (⟨3,0⟩,shifted) ∧ redirect wrongKind=redirect full ∧
    redirect explicit18=redirect full := by
  repeat' first | apply And.intro | rfl

def sheetForm (l : Level) (m : Medium) : Dossier :=
  let p := full.doc.evidence
  let q := {p with page:={p.page with medium:=m}}
  {full with doc:={full.doc with origin:=.deal l true,evidence:=q}}
def failed := sheetForm .notarial (.notarized true false)
def paper := sheetForm .notarial (.paper true)
def high := sheetForm .written (.notarized true true)
def noConsent := {full with messages:=[]}

theorem writing :
    form (sheetForm .written (.paper true)).doc .minimum=some true ∧
    redirect (sheetForm .written (.paper true))=some (⟨3,0⟩,shifted) ∧
    form (sheetForm .written .oral).doc .minimum=some false ∧
    transaction (sheetForm .written .oral).doc=.ok ⟨.written,.oral,.evidenceMissing,true⟩ ∧
    redirect (sheetForm .written .oral)=none ∧
    form (sheetForm .oral .oral).doc .minimum=none := by
  repeat' first | apply And.intro | rfl

theorem defects :
    form paper.doc .minimum=some false ∧ form failed.doc .identical=some false ∧
    transaction failed.doc=.ok ⟨.notarial,.written,.invalid,false⟩ ∧
    filing failed .neitherKnewNorShouldKnow=some (some 19,.ok .registered) ∧
    (ruling failed).bind (fun r => r.toOption.map (·.finding))=some (.form .invalid) ∧
    report failed=some (some 19,.ok .noTransfer) ∧ redirect failed=none ∧
    report paper=report failed ∧ redirect paper=none ∧
    form high.doc .minimum=some true ∧ form high.doc .identical=some false ∧
    redirect high=some (⟨3,0⟩,shifted) ∧
    form {full.doc with origin:=.unknown} .minimum=none ∧
    ruling {full with doc:={full.doc with origin:=.unknown}}=none ∧
    form noConsent.doc .minimum=some true ∧
    filing noConsent .neitherKnewNorShouldKnow=some (some 19,.ok .registered) ∧
    ruling noConsent=some (.ok ⟨.noConsent,.originalOnly,some ⟨2,0⟩,none,false⟩) ∧
    report noConsent=some (some 19,.ok .noTransfer) ∧ redirect noConsent=none ∧
    duties noConsent=some (.ok (some ⟨6,1,.refrain (.shop 24 3,1)⟩,none)) := by
  repeat' first | apply And.intro | rfl

def swappedPage := {full.doc with evidence:={full.doc.evidence with draft:=Flip.draft full.doc.draft}}
def swappedVote := {full with votes:=[⟨full.doc.draft.text,6,⟨2,0⟩⟩,
  ⟨Flip.text full.doc.draft.text,7,⟨2,0⟩⟩]}
def swappedNote := put ban 19 .registered ⟨8,0⟩ (Flip.draft ban.doc.draft)
def swappedIndex := {full with book:={full.book with source:=Flip.bond full.doc.source}}
def extra (t : Moment) := {full with votes:=⟨full.doc.draft.text,8,t⟩::full.votes}



theorem tampering :
    transaction swappedPage=.ok ⟨.notarial,.notarial,.compliant,false⟩ ∧
    form swappedPage .minimum=none ∧ redirect {full with doc:=swappedPage}=none ∧
    form {full.doc with source:=Flip.bond full.doc.source} .minimum=none ∧
    form swappedVote.doc .minimum=some true ∧ ruling swappedVote=none ∧
    redirect swappedVote=none ∧ report swappedVote=none ∧
    report swappedIndex=none ∧ redirect swappedIndex=some (⟨3,0⟩,shifted) ∧
    report swappedNote=some (some 19,.ok .protectedThirdParty) ∧
    redirect swappedNote=some (⟨3,0⟩,shifted) ∧
    ruling (extra ⟨8,0⟩)=none ∧ redirect (extra ⟨8,1⟩)=some (⟨3,0⟩,shifted) ∧
    ruling {full with votes:=[⟨full.doc.draft.text,6,⟨2,0⟩⟩]}=none := by
  repeat' first | apply And.intro | rfl

def joint := put (packet (sheet (.shop 24 3) .abstain .creditorAndIncoming))
def triple := put (packet (sheet (.shop 24 3) .abstain .three))

theorem notSole :
    report joint=some (some 19,.ok .registered) ∧
    ruling joint=some (.ok ⟨.transferred,.solidary,some ⟨2,0⟩,some ⟨2,0⟩,false⟩) ∧
    duties joint=some (.ok (some ⟨6,1,.refrain (.shop 24 3,1)⟩,some ⟨7,1,.refrain (.shop 24 3,1)⟩)) ∧
    redirect joint=none ∧ report triple=some (some 19,.ok .registered) ∧
    redirect triple=some (⟨2,0⟩,shifted) := by
  repeat' first | apply And.intro | rfl

def promised (d : Nat) (version:=4) :=
  let r := Assumption.Trials.prior (deal full.doc.draft) d version
  {full with advance:=r.advance,messages:=r.messages}

theorem notice :
    redirect (promised 8)=some (⟨8,0⟩,shifted) ∧
    ruling (promised 9)=some (.ok ⟨.awaitingNotice,.originalOnly,some ⟨2,0⟩,none,false⟩) ∧
    redirect (promised 9)=none ∧ report (promised 9)=some (some 19,.ok .noTransfer) ∧
    redirect (promised 8 5)=none ∧
    report (promised 8 5)=some (some 19,.ok .noTransfer) := by
  repeat' first | apply And.intro | rfl



def pair (o : Object) (m : Dogma.Mode) (seal consent : Bool) (z : Index) : Dossier :=
  let f := packet (sheet o m)
  let p := f.doc.evidence
  let x := {f.doc with evidence:={p with page:={p.page with medium:=.notarized true seal}}}
  {f with doc:=x,book:=z,messages:=if consent then f.messages else []}

private theorem paired (o m seal consent z) :
    let f := pair o m seal consent z
    inspect f.doc=true ∧ eligible f=true ∧
    history f=(if consent then Assumption.Trials.late Assumption.Trials.two 3
      else Assumption.Trials.gathered Assumption.Trials.two 2) := by
  let f := pair o m seal consent z
  have p : inspect f.doc=true := by
    have a : f.doc.draft.text.subject=f.doc.source := rfl
    have b : f.doc.evidence.draft=f.doc.draft := rfl
    unfold inspect
    simp only [a,b,beq_self_eq_true]
    rfl
  have h : history f=(if consent then Assumption.Trials.late Assumption.Trials.two 3
      else Assumption.Trials.gathered Assumption.Trials.two 2) := by
    have votes : f.votes=[⟨f.doc.draft.text,6,⟨2,0⟩⟩,⟨f.doc.draft.text,7,⟨2,0⟩⟩] := rfl
    simp only [history,votes,Takeover.signatures,List.filter_cons,beq_self_eq_true,if_true]
    cases consent <;> rfl
  refine ⟨p,?_,h⟩
  change eligible f=true
  unfold eligible
  rw [h,p]
  cases consent <;> rfl

theorem pair_iff (o m seal consent z t b) :
    redirect (pair o m seal consent z)=some (t,b) ↔
    seal=true ∧ consent=true ∧ t=⟨3,0⟩ ∧ b=⟨21,17,5,.agreement,7,1,m,o,1⟩ := by
  obtain ⟨p,g,h⟩ := paired o m seal consent z
  unfold redirect starts form ruling
  rw [p,g,h]
  cases seal <;> cases consent
  · change none=some (t,b) ↔ _
    simp
  · change none=some (t,b) ↔ _
    simp
  · change none=some (t,b) ↔ _
    simp
  change some (⟨3,0⟩,(⟨21,17,5,.agreement,7,1,m,o,1⟩ : Bond))=some (t,b) ↔ _
  simp [eq_comm]


theorem chain_iff (o m seal consent z t b k) :
    let f := pair o m seal consent z
    (redirect f=some (t,b) ∧ report f=some (some k,.ok .registered)) ↔
    (seal=true ∧ consent=true ∧ t=⟨3,0⟩ ∧ b=⟨21,17,5,.agreement,7,1,m,o,1⟩) ∧
    Selected f (some k) ∧ NoPrior f.doc z k ∧ seen f.doc z k := by
  let f := pair o m seal consent z
  have out : outsider f.doc 8 := by
    change (8:Person)≠1 ∧ (8:Person)≠6 ∧ (8:Person)≠7
    decide
  dsimp only
  rw [←pair_iff]
  apply and_congr_right
  intro h
  exact (afterChange f t b 8 .neitherKnewNorShouldKnow k out h).trans (filed ..)

end Dogma.Assumption.Takeover.Silence.Tests
