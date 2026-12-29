import Dogma.BareSecurityGuarantee
import Dogma.GuaranteePairedSpecTests
import Dogma.CessionBundleTrials

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
namespace Dogma.BareSecurity.Tests
open Guarantee.Match.Title.Spec.Trial (smaller receipt)
open Guarantee.Assignee.Tests (pack control posted cut)
open Cession.Bundle (Satellite)
open Ordinary (Inventory)
open Independent (Note)
open Obligations.IndependentGuarantee (AssignmentClause)



def initial := Guarantee.Match.Title.Spec.Trial.q.secured
def listed := {initial with terms:={initial.terms with security:=some 5}}
def file : File :=
  ⟨⟨listed,[receipt],.yes⟩,
   {smaller.primary with terms:=listed.terms},smaller.source⟩
def sale : Sale := ⟨smaller.pact,smaller.permitted⟩
def surety : Inventory :=
  ⟨{term:={key:=5},deal:=7,primaryKey:=11,holder:=1,kind:=.guaranty,
    since:=⟨1,2⟩,amount:=some 50},[],true,listed.b,3,.no⟩
def pledge := {surety with focus:={surety.focus with kind:=.collateral},provider:=2}
def note (c : AssignmentClause) : Note :=
  let x := Guarantee.Match.Title.Tests.changed c
  ⟨x.grant,x.edition,x.marks,x.side,true⟩
def bank := note .withConsent
def free := {note .withoutConsent with side:={bank.side with assent:=none}}
def absent := {bank with side:={bank.side with assent:=none}}

def queries (f : File) (s : Sale) (b : Security) :=
  (assess f b (.security .yes),assess f b (.main s),assess f b (.both s))

theorem oneBalance :
    paid file = 25 ∧ file.primary.b.units = 75 ∧
    queries file sale (.ordinary surety .together) =
      (some .isolated,some .together,some .together) ∧
    queries file sale (.ordinary pledge .together) =
      (some .isolated,some .together,some .together) ∧
    queries file sale (.independent bank) =
      (some .isolated,some .mainAlone,some .together) ∧
    queries file sale (.independent free) =
      (some .isolated,some .mainAlone,some .together) ∧
    queries file sale (.independent (note .prohibited)) =
      (some .isolated,some .mainAlone,some .noClause) ∧
    queries file sale (.ordinary surety .enumerate) =
      (some .isolated,some .excepted,some .together) := by
  repeat' first | apply And.intro | rfl

def stockResult (i : Inventory) (n := false) :=
  (Ordinary.bundle file i .together sale n).map fun p =>
    (p.1.b.creditor,p.1.b.units,p.1.terms.security,p.2.map fun a => (a.holder,a.amount))

def retained := {pledge with focus:={pledge.focus with term:={key:=5,contract:=some .retain}}}
def byLaw := {retained with focus:={retained.focus with term:={key:=5,law:=some .convey,contract:=some .retain}}}
def ineffective := {retained with focus:={retained.focus with term:={retained.focus.term with valid:=false}}}
def omitted := {surety with focus:={surety.focus with term:={key:=5,law:=some .retain}}}
def checked (i : Inventory) := assess file (.ordinary i .together)

theorem ordinaryScope :
    stockResult pledge = some (4,75,some 5,[(4,some 50)]) ∧
    stockResult retained = some (4,75,none,[]) ∧
    stockResult omitted true = some (4,75,none,[]) ∧
    checked retained (.main sale) = some .excepted ∧
    checked omitted (.both sale) = some .excepted ∧
    checked byLaw (.main sale) = some .together ∧
    checked ineffective (.main sale) = some .together ∧
    checked {pledge with complete:=false} (.main sale) = none ∧
    checked {pledge with other:=[pledge.focus]} (.both sale) = none := by
  repeat' first | apply And.intro | rfl

def isolated (a : Satellite) :=
  checked {surety with focus:=a} (.security .yes)

theorem falseIsolation :
    isolated {surety.focus with holder:=4} = none ∧
    isolated {surety.focus with primaryKey:=12} = none ∧
    isolated {surety.focus with term:={key:=6}} = none ∧
    isolated {surety.focus with linked:=false} = none ∧
    isolated {surety.focus with deal:=9} = none ∧
    isolated {surety.focus with kind:=.penalty} = none ∧
    isolated {surety.focus with kind:=.lateInterest} = none ∧
    isolated {surety.focus with since:=⟨14,3⟩} = none ∧
    isolated {surety.focus with ended:=some ⟨14,2⟩} = none ∧
    isolated {surety.focus with ended:=some ⟨14,3⟩} = some .isolated ∧
    checked {surety with provider:=2} (.security .yes) = none ∧
    checked {surety with original:={listed.b with source:=42}} (.security .yes) = none ∧
    checked {surety with special:=.unknown} (.security .yes) = none ∧
    checked {surety with special:=.yes} (.security .yes) = none ∧
    checked surety (.security .unknown) = none ∧
    assess file (.independent free) (.security .unknown) = none := by
  repeat' first | apply And.intro | rfl

theorem fallback :
    let a := Ordinary.facility pledge
    access file.primary.b a 1 = some (5,2) ∧
    access file.primary.b (moved file a) 1 = none ∧
    access file.primary.b (moved file a) 4 = none ∧
    access (acquired file) (moved file a) 4 = some (5,2) ∧
    potential file.primary.b a 1 50 80 = 50 ∧
    potential file.primary.b (moved file a) 1 50 80 = 0 ∧
    potential file.primary.b a 1 50 0 = 0 ∧
    potential (acquired file) (moved file a) 4 90 80 = 75 := by
  repeat' first | apply And.intro | rfl

def pair (i : Note) := assess file (.independent i) (.both sale)
def changeSide (toParty : Person) (t : Moment) :=
  {free with side:={free.side with change:=⟨4,⟨1,toParty,t⟩⟩}}
def consentAt (slot : Nat) :=
  {bank with side:={bank.side with assent:=some (Guarantee.Match.grant slot)}}

theorem conditions :
    pair absent = some .consentRequired ∧
    pair {absent with consentsComplete:=false} = none ∧
    pair {bank with consentsComplete:=false} = some .together ∧
    pair (consentAt 2) = some .together ∧ pair (consentAt 3) = some .consentRequired ∧
    pair {bank with side:={bank.side with assent:=some {Guarantee.Match.grant 2 with deal:=6}}} =
      some .consentRequired ∧
    pair {bank with side:={bank.side with assent:=some {Guarantee.Match.grant 2 with guarantor:=9}}} =
      some .consentRequired ∧
    pair (changeSide 5 ⟨14,2⟩) = some .differentPair ∧
    pair (changeSide 4 ⟨14,1⟩) = some .differentPair ∧
    pair {free with side:={free.side with instrument:=9}} = none ∧
    pair {free with side:={free.side with change:=⟨4,⟨6,4,⟨14,2⟩⟩⟩}} = none ∧
    pair {free with grant:={free.grant with contract:=99}} = none ∧
    pair {free with marks:=bank.marks} = none ∧
    pair {free with side:={free.side with change:={free.side.change with id:=12}}} = none := by
  repeat' first | apply And.intro | rfl

def pay (f : File) (i : Note) (s : Sale) (beneficiary := 4) :=
  (Guarantee.Match.Title.Spec.verified f.book (Independent.deal f i s) control
    (pack 4) {posted beneficiary 40 with uid:=6} cut).map fun z =>
      (z.1.acquired.b.units,z.1.acquired.b.creditor,z.2)

def one (t : Moment) : File :=
  let delivery := {receipt with time:=t,what:={receipt.what with units:=99}}
  {file with book:={file.book with prior:=[delivery]},primary:={file.primary with b:={file.primary.b with units:=1}}}

def amount (n : Nat) := {sale with pact:={sale.pact with quantity:=n}}
def before := one ⟨14,1⟩

theorem laterPayment :
    pay file bank sale = some (75,4,4,60,60,40) ∧
    pay file free sale = some (75,4,4,60,60,40) ∧
    pay file absent sale = none ∧
    pay file (changeSide 5 ⟨14,2⟩) sale = none ∧
    pay file bank sale 1 = none ∧ pair bank = some .together ∧
    queries before (amount 1) (.independent bank) =
      (some .isolated,some .mainAlone,some .together) ∧
    pay before bank (amount 1) = some (1,4,4,60,60,40) ∧
    pay (one ⟨14,2⟩) bank (amount 1) = none ∧
    pay before bank (amount 100) = none := by
  repeat' first | apply And.intro | rfl

def unknown := {file with book:={file.book with known:=.unknown}}
def different (b : Bond) := {file with primary:={file.primary with b:=b}}
def exhausted :=
  {different {file.primary.b with units:=0} with
    book:={file.book with prior:=[{receipt with what:={receipt.what with units:=100}}]}}
def undetermined (f : File) :=
  (queries f sale (.ordinary pledge .together),queries f sale (.independent bank))
def noAnswer : Option Finding × Option Finding × Option Finding := (none,none,none)

theorem noInference :
    undetermined unknown = (noAnswer,noAnswer) ∧
    undetermined exhausted = (noAnswer,noAnswer) ∧
    undetermined {file with book:={file.book with prior:=[receipt,receipt]}} = (noAnswer,noAnswer) ∧
    undetermined (different {file.primary.b with object:=.money 2}) = (noAnswer,noAnswer) ∧
    undetermined (different {file.primary.b with basis:=.statute}) = (noAnswer,noAnswer) ∧
    undetermined (different {file.primary.b with source:=8}) = (noAnswer,noAnswer) ∧
    undetermined (different {file.primary.b with debtor:=8}) = (noAnswer,noAnswer) ∧
    queries (one ⟨14,2⟩) (amount 1) (.independent bank) = noAnswer ∧
    queries file (amount 76) (.independent bank) = (some .isolated,none,none) ∧
    queries file (amount 74) (.ordinary pledge .together) = (some .isolated,none,none) ∧
    queries file {sale with pact:={sale.pact with willGive:=false}} (.independent free) =
      (some .isolated,none,none) ∧
    queries file {sale with pact:={sale.pact with willTake:=false}} (.ordinary surety .together) =
      (some .isolated,none,none) := by
  repeat' first | apply And.intro | rfl

open Cession.Bundle.Trials (loan credit guarantee)
open Cession.Trials (m)



theorem counter :
    let wrong := different {file.primary.b with basis:=.statute}
    (Ordinary.bundle wrong pledge .together sale true).isSome = true ∧
    assess wrong (.ordinary pledge .together) (.both sale) = none ∧
    (Ordinary.bundle file pledge .together (amount 76) true).isSome = true ∧
    assess file (.ordinary pledge .together) (.both (amount 76)) = none ∧
    pair bank = some .together ∧ pay file bank sale 1 = none ∧
    (Guarantee.Match.recorded Guarantee.bank file.route.date .withConsent
      [Independent.primary file] [absent.side]) = false ∧
    pair {absent with consentsComplete:=false} = none ∧
    pair absent = some .consentRequired := by
  repeat' first | apply And.intro | rfl

def oldFile : File := ⟨⟨loan,[],.yes⟩,loan,m⟩
def oldInventory : Ordinary.Inventory :=
  ⟨{guarantee with kind:=.collateral,amount:=some 50},[credit],true,loan.b,4,.no⟩
def oldSale : Sale := ⟨⟨3,6,true,true,100⟩,true⟩

theorem withInterest :
    queries oldFile oldSale (.ordinary oldInventory .together) =
      (some .isolated,some .together,some .together) ∧
    ((Ordinary.bundle oldFile oldInventory .together oldSale false).map fun z =>
      (z.1.terms.interestTerms,z.1.terms.security,z.2.map fun a => (a.term.key,a.holder))) =
      some (some 11,some 12,[(12,6),(11,6)]) ∧
    assess oldFile (.ordinary {oldInventory with other:=[]} .together) (.security .yes) = none := by
  repeat' first | apply And.intro | rfl

def reference (k : Option Key) : File :=
  let attrs := {file.primary.terms with security:=k}
  let book := {file.book with secured:={file.book.secured with terms:=attrs}}
  {file with book:=book,primary:={file.primary with terms:=attrs}}



theorem wrongPointer :
    pay (reference none) bank sale = some (75,4,4,60,60,40) ∧
    assess (reference none) (.independent bank) (.both sale) = some .together ∧
    pay (reference (some 9)) bank sale = some (75,4,4,60,60,40) ∧
    queries (reference (some 9)) sale (.independent bank) = noAnswer ∧
    queries (reference (some 9)) sale (.ordinary surety .together) = noAnswer ∧
    Ordinary.reserve file pledge 80 false = some 50 ∧
    Ordinary.reserve file pledge 80 true = some 0 ∧
    Ordinary.reserve file {pledge with focus:={pledge.focus with amount:=none}} 80 false = none := by
  repeat' first | apply And.intro | rfl

theorem witnesses :
    Live file ∧ Sold file sale ∧ Ordinary.Listed file pledge true ∧
    Independent.Issued file bank ∧ Independent.AtTransfer file bank ∧
    Independent.Payment file bank sale control (pack 4) {posted 4 40 with uid:=6} cut
      4 (60,60,40) := by
  have ok : Independent.AtTransfer file bank := ⟨rfl,by decide,.inr rfl⟩
  have cash := (Independent.verified_iff file bank sale control (pack 4)
    {posted 4 40 with uid:=6} cut 4 (60,60,40) ok).mp
  have h : ∃ z, Guarantee.Match.Title.Spec.verified file.book (Independent.deal file bank sale)
      control (pack 4) {posted 4 40 with uid:=6} cut = some (z,4,60,60,40) :=
    ⟨Cession.splitAt file.primary file.route 75,rfl⟩
  have facts := (Independent.together_iff ..).mp (cash h).1
  exact ⟨facts.1.1,facts.2.1,(Ordinary.listed_iff ..).mp rfl,facts.1,ok,(cash h).2⟩

end Dogma.BareSecurity.Tests
