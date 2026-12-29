import Dogma.ThirdInKindRights
import Dogma.InnerGiftTests

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.ThirdInKind.Tests
open Replacement InnerGift GiftSeries

def terms : Attributes := ⟨⟨7,0⟩,some 55,some 77⟩
def lot : Object := .thing 8
def debt (o : Object) : Bond :=
  {InnerGift.Tests.initial.principal with object:=o,units:=10}
def ledger (o : Object) : Book := ⟨debt o,none,[]⟩
def book := ledger lot

def act (o : Object) (amount uid day : Nat) (who : Person := 30) : Request :=
  let r := Actor.forDebtor o who day amount
  let t : Foreign.Tender :=
    {frame:={r with principal:=debt o,proposal:={r.proposal with uid}},due:=terms.due}
  ⟨{t,received:=true},t.frame.proposal,.other,t.frame.proposal.time,.listed,.someValue,{},terms⟩

def present (x : Request) (id : Key) (date : Moment) (yes : Bool) :=
  let g : Generosity := ⟨30,10,7,true,yes⟩
  {x with f:={x.f with gift:=some g},reason:=.gift ⟨id,x.f.bond,x.f.act,date,g⟩}

def share (o : Object) (n left : Nat) : Portion :=
  ⟨20,left,{debt o with creditor:=30,units:=n},terms⟩
def ten := share lot 10 0
def raw := act lot 10 703 2
def will (yes : Bool) := present raw 810 ⟨2,1⟩ yes
def brief (b : Book) (q : Request) := (run b q).map fun z =>
  (z.gift,z.after.principal.units,z.required,z.quotation.right,z.quotation.detail,
   z.explanation.right,z.explanation.detail)
def old (b : Book) (q : Request) := (step b q).bind (·.quotation.detail)




def lateDoc := present raw 810 ⟨2,2⟩ false
theorem benefit05 :
    raw.f.bond=⟨7,17,5,.agreement,10,20,.doAct,.thing 8,10⟩ ∧
    raw.receipt=⟨703,17,⟨2,1⟩,⟨7,30,20,.thing 8,10⟩⟩ ∧
    (will false).receipt=(will true).receipt ∧
    old book (will true)=some ten ∧ step book (will false)=none ∧
    law (will false) (permit (will false))=some ten ∧
    Cession.Third.transfer (will false).f {} terms 703=none ∧
    cash (outside book) (will false)=none ∧ record book (will false) .someValue=none ∧
    brief book (will false)=some (.intended,0,false,.entitled 10,some ten,.unreconciled,none) ∧
    brief book (will true)=some (.given,0,false,.entitled 10,some ten,.noTransfer,none) ∧
    verified book (will false) .citation {}=some ten ∧
    verified book (will true) .author {}=none ∧
    lateDoc.f=(will false).f ∧ run book lateDoc=none ∧
    receive (outside book) lateDoc=receive (outside book) (will false) ∧
    verified book lateDoc .citation {}=some ten := by
  repeat' first | apply And.intro | rfl




def rub : Object := .money 1
def two (o : Object) : Book :=
  ⟨debt o,some ⟨{InnerGift.Tests.second with units:=10,object:=o},true,false,false,[]⟩,[]⟩
def offer (o : Object) (n : Nat) (yes : Bool) := present (act o n 51 5) 50 ⟨5,0⟩ yes
def dispute := offer rub 10 false
def prior := {dispute with cut:=⟨5,0⟩}
def cash10 := share rub 10 0

theorem owner63 :
    dispute.receipt=(offer rub 10 true).receipt ∧
    old (two rub) (offer rub 10 true)=some cash10 ∧
    step (two rub) dispute=none ∧ solution .quotation dispute.f=.unreconciled ∧
    Cession.Third.transfer dispute.f {} terms 51=none ∧
    law dispute true=some cash10 ∧ law prior true=none ∧
    dispute.receipt=prior.receipt ∧ dispute.f=prior.f ∧
    (record (two rub) dispute .someValue).map fromCash=run (two rub) dispute ∧
    brief (two rub) dispute=some (.intended,0,false,.entitled 10,some cash10,.unreconciled,none) ∧
    receive (outside (two rub)) prior=none ∧ run (two rub) prior=none ∧
    verified (two rub) prior .citation {}=none ∧
    brief (two lot) (offer lot 10 false)=some (.intended,0,false,.entitled 10,some ten,.unreconciled,none) ∧
    cash (outside (two lot)) (offer lot 10 false)=none := by
  repeat' first | apply And.intro | rfl

def free (x : Request) := {x with f:={x.f with independentInterest:=true}}
def free10 := free raw
def author10 := {free10 with cut:=⟨8,0⟩}
def fullResult : Report :=
  ⟨⟨⟨{debt lot with units:=0},none,[raw.receipt]⟩,false,
    ⟨.entitled 10,some ten⟩,⟨.entitled 10,some ten⟩⟩,.other⟩
def bothRights : Cession.Share :=
  ⟨⟨{debt lot with units:=0},.ordinary,terms⟩,
   ⟨⟨7,17,5,.agreement,10,30,.doAct,.thing 8,10⟩,.ordinary,terms⟩,703,⟨2,1⟩⟩

theorem full :
    ReadingOf book author10 fullResult ∧
    run book author10=some fullResult ∧
    verified book author10 .citation {}=some ten ∧ verified book author10 .author {}=some ten ∧
    Cession.explain (title author10) (event author10) author10.cut (referral author10 {})=
      .shifted bothRights ∧
    Cession.Third.project bothRights=ten ∧
    (run book raw).map (·.explanation.right)=some .notDetermined ∧
    brief book {free10 with f:={free10.f with otherCompensation:=4}}=
      some (.other,0,false,.entitled 10,some ten,.notDetermined,none) ∧
    run book author10=run book free10 := by
  refine ⟨(run_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

def four := free (act lot 4 703 2)
def divided : Limits := {divisible:=true}
def pickup := {four with limits:=divided}
def delivery := {pickup with limits:={divided with greaterBurden:=true}}
def fourth := share lot 4 6
def approve (q : Request) (atTime : Moment) (who : Person := 10) : Conditions :=
  {changeBurden:=true,approvals:=[⟨(event q).move,who,atTime,false⟩]}

theorem portions :
    brief book pickup=some (.other,6,false,.entitled 4,some fourth,.entitled 4,some fourth) ∧
    verified book pickup .author {}=some fourth ∧
    verified book pickup .citation {}=some fourth ∧
    brief book four=some (.other,6,false,.entitled 4,none,.entitled 4,none) ∧
    ((receive (outside book) delivery).map (·.after.principal.units))=some 6 ∧
    permit delivery=false ∧ permission delivery (approve delivery ⟨2,1⟩)=some true ∧
    verified book delivery .citation (approve delivery ⟨2,1⟩)=none ∧
    verified book {pickup with limits:={divided with nonCashRestriction:=true}} .citation {}=none ∧
    verified book {pickup with limits:={divided with monetaryPartBan:=true}} .citation {}=some fourth ∧
    verified (ledger rub) (free (act rub 4 703 2)) .author {}=some (share rub 4 6) ∧
    verified (ledger rub) {free (act rub 4 703 2) with limits:={monetaryPartBan:=true}}
      .author {}=none ∧
    brief book {offer lot 4 true with limits:=divided}=
      some (.given,6,false,.entitled 4,some fourth,.noTransfer,none) := by
  repeat' first | apply And.intro | rfl

def setOfTen (q : Request) :=
  {q with f:={q.f with t:={q.f.t with allTogether:=true}}}
def canvas := free (act (.thing 9) 1 704 2)
def picture : Request :=
  let r := canvas.f.t.frame
  let t := {canvas.f.t with frame:={r with principal:={r.principal with units:=1}},divisible:=false}
  {canvas with f:={canvas.f with t}}
def pictureBook : Book := ⟨picture.f.bond,none,[]⟩



theorem whole :
    verified pictureBook picture .citation {}=some (share (.thing 9) 1 0) ∧
    verified book (setOfTen free10) .citation {}=some ten ∧
    law (setOfTen pickup) (permit (setOfTen pickup))=some fourth ∧
    Foreign.taken (setOfTen pickup).f.t true=true ∧
    receive (outside book) (setOfTen pickup)=none ∧
    run book (setOfTen pickup)=none ∧
    receive (outside book) {pickup with f:={pickup.f with t:={pickup.f.t with divisible:=false}}}=none ∧
    verified book {free10 with limits:={personalBan:=true}} .citation {}=none ∧
    Cession.change {title free10 with char:=.otherInseparable} (event free10) free10.cut true=none := by
  repeat' first | apply And.intro | rfl

def receiptFor (x : Request) (yes : Bool) :=
  {x with f:={x.f with received:=yes}}
def threaten (x : Request) (who : Person) :=
  let t : Foreign.Threat := ⟨who,10,7,81,81,true,true,x.f.bond,x.f.act⟩
  {x with f:={x.f with t:={x.f.t with threats:=[t]}}}
def assessed (q : Request) := Foreign.PartialDefence.assess q.parties q.f.t
def afterDue (o : Object) := act o 10 705 8

theorem acceptance :
    fromOffer book pickup raw.receipt .citation {}=some fourth ∧
    fromOffer book pickup (act lot 3 703 2).receipt .citation {}=none ∧
    fromOffer book pickup (act lot 10 703 2 31).receipt .citation {}=none ∧
    fromOffer book pickup (act rub 10 703 2).receipt .citation {}=none ∧
    assessed pickup=.mayRefuse ∧
    Foreign.PartialDefence.objections pickup.f.t=[.part] ∧
    verified book (receiptFor pickup false) .citation {}=none ∧
    assessed free10=.unresolved ∧ assessed (threaten free10 30)=.required ∧
    assessed (threaten free10 31)=.unresolved ∧
    verified book (threaten free10 31) .author {}=some ten ∧
    verified book (receiptFor (threaten free10 30) false) .citation {}=none ∧
    assessed (afterDue rub)=.required ∧ assessed (afterDue lot)=.unresolved := by
  repeat' first | apply And.intro | rfl

def exception388 : Conditions := {departure:=some ⟨.assignment388,.nature,true⟩}
def burden : Conditions := {changeBurden:=true}
def countersigned := approve author10 ⟨2,1⟩
def checkLaw (x : Request) (c : Conditions) :=
  Cession.explain (title x) (event x) x.cut (referral x c)

theorem permissions :
    permit author10=true ∧ permission author10 burden=some false ∧
    checkLaw author10 burden=.restricted ∧ verified book author10 .citation burden=none ∧
    verified book author10 .citation countersigned=some ten ∧
    verified book author10 .citation (approve author10 ⟨2,2⟩)=none ∧
    verified book author10 .citation (approve author10 ⟨2,1⟩ 20)=none ∧
    verified book author10 .citation (approve (act lot 10 704 2) ⟨2,1⟩)=none ∧
    verified book author10 .author {countersigned with prepaymentShort:=1}=none ∧
    verified book author10 .citation {contractBan:=true}=none ∧
    verified book author10 .citation {essential:=true}=none ∧
    permission author10 exception388=none ∧ checkLaw author10 exception388=.undetermined ∧
    verified book author10 .citation exception388=none ∧
    verified book author10 .citation {departure:=some ⟨.warranty390,.act,false⟩}=some ten ∧
    verified (ledger rub) (free (act rub 10 703 2)) .author burden=some cash10 ∧
    permission (will true) {}=permission (will false) {} := by
  repeat' first | apply And.intro | rfl

def letter : Cession.Mail.Letter :=
  ⟨(event author10).move,20,10,30,true,true,⟨3,1⟩,some ⟨4,1⟩⟩
def mailbox : Cession.Mail.Box := ⟨.writing,[letter],[]⟩
def plea : Plea := ⟨some book.principal,ten.acquired,⟨7,10,20,⟨4,1⟩,⟨5,1⟩,⟨6,0⟩,true⟩⟩
def heard (r : Cession.Defence.Reading) (e : Plea) :=
  hearing book author10 .citation {} mailbox r e
def later := {plea with plea:={plea.plea with arisen:=⟨4,2⟩}}
def readyThen := {plea with plea:={plea.plea with available:=⟨4,1⟩}}
def otherDebt := {plea with debt:=some {book.principal with source:=66}}
def reverseDates : Cession.Mail.Box :=
  {mailbox with letters:=[{letter with reached:=some ⟨3,0⟩}]}

theorem objections :
    Cession.Defence.arrivals mailbox [(event author10).move] author10.cut=[⟨4,1⟩] ∧
    heard .basis plea=some (ten,true) ∧ heard .held plea=some (ten,false) ∧
    heard .basis readyThen=some (ten,true) ∧ heard .held readyThen=some (ten,true) ∧
    heard .basis later=some (ten,false) ∧
    heard .basis {plea with plea:={plea.plea with against:=31}}=some (ten,false) ∧
    heard .basis {plea with plea:={plea.plea with learned:=⟨8,1⟩}}=some (ten,false) ∧
    heard .basis otherDebt=none ∧ heard .basis {plea with debt:=none}=none ∧
    heard .basis {plea with demand:=cash10.acquired}=none ∧
    hearing book author10 .author {} reverseDates .basis plea=none ∧
    hearing book author10 .author {} mailbox .basis plea=some (ten,true) ∧
    hearing book author10 .citation burden mailbox .basis plea=none ∧
    hearing book {will true with cut:=author10.cut} .author {} mailbox .basis plea=none ∧
    hearing book {will true with cut:=author10.cut} .citation {} mailbox .basis plea=some (ten,true) ∧
    hearing book {pickup with cut:=author10.cut} .citation {} mailbox .basis plea=none ∧
    hearing book {pickup with cut:=author10.cut} .citation {} mailbox .basis
      {plea with demand:=fourth.acquired}=some (fourth,true) := by
  repeat' first | apply And.intro | rfl

def inventory : Competition.Attach.Inventory :=
  ⟨book.principal,terms.due,true,InnerGift.Tests.refs.entries.map
    (fun s => {s with since:=⟨1,0⟩})⟩
def securityHeld := {free10 with limits:={agreementKeepsSecurity:=true}}
def withoutSecurity := {ten with terms:={terms with security:=none}}

theorem composition :
    documented book free10 .author {} inventory=some ten ∧
    documented book (will false) .citation {} inventory=some ten ∧
    Competition.Attach.audit .quotation (will false).f {} terms inventory=none ∧
    documented book free10 .author {} {inventory with complete:=false}=none ∧
    documented book free10 .author {} {inventory with debt:=debt rub}=none ∧
    documented book free10 .author {} {inventory with entries:=InnerGift.Tests.refs.entries}=none ∧
    verified book securityHeld .author {}=some withoutSecurity ∧
    documented book securityHeld .author {} inventory=none ∧
    verified book {free10 with terms:={terms with due:=⟨2,1⟩}} .citation {}=none ∧
    verified book {free10 with terms:={terms with interestTerms:=some 77}} .citation {}=none := by
  repeat' first | apply And.intro | rfl



def onAccount (o : Object) (n : Nat) :=
  let q := act o n 41 5
  let z := InnerGift.Tests.taskOrder
  let d : DebtCredit := ⟨{InnerGift.Tests.second with units:=10,object:=o},n,41⟩
  let f := {q.f with own:=some d,t:={q.f.t with frame:={q.f.t.frame with directions:=[z]}}}
  {q with f,reason:=.directed z d}
def balancesAt (o : Object) (n : Nat) := (run (two o) (onAccount o n)).map fun z =>
  (z.after.principal.units,face z.after,z.quotation.detail,z.explanation.right)

theorem ownDebt :
    old (two rub) (onAccount rub 4)=some (share rub 4 6) ∧
    balancesAt rub 4=some (6,6,some (share rub 4 6),.noTransfer) ∧
    balancesAt rub 7=some (3,3,some (share rub 7 3),.noTransfer) ∧
    balancesAt lot 10=some (0,0,some ten,.noTransfer) ∧
    verified (two lot) (onAccount lot 10) .author {}=none ∧
    verified (two lot) (onAccount lot 10) .citation {}=some ten := by
  repeat' first | apply And.intro | rfl

def otherUID := {raw with receipt:={raw.receipt with uid:=999}}
def bogus := {raw with f:={raw.f with t:={raw.f.t with frame:=
  {raw.f.t.frame with proposal:=(act rub 10 703 2).receipt}}},receipt:=(act rub 10 703 2).receipt}
def badSource := {book with principal:={book.principal with source:=66}}

theorem substitutions :
    law otherUID true=some ten ∧ verified book otherUID .citation {}=none ∧
    verified badSource raw .citation {}=none ∧
    verified book bogus .citation {}=none ∧
    verified book (act lot 10 703 2 10) .citation {}=none ∧
    verified book (act lot 10 703 2 20) .citation {}=none ∧
    verified book (act lot 10 703 2 31) .citation {}=some
      {ten with acquired:={ten.acquired with creditor:=31}} ∧
    verified book (act lot 0 703 2) .citation {}=none ∧
    verified book (act lot 11 703 2) .citation {}=none ∧
    verified book {raw with f:={raw.f with t:={raw.f.t with elsewhereDefective:=true}}}
      .citation {}=none ∧
    receive (outside {book with history:=[raw.receipt]}) raw=none ∧
    verified book (act rub 10 703 2) .citation {}=none := by
  repeat' first | apply And.intro | rfl



theorem no_inference :
    ¬ ∃ f : GiftSeries.Receipt → Option Portion, ∀ x,
      receive (outside book) x=some fullResult.out →
      verified book x .author {}=f fullResult.out := by
  rintro ⟨f,u⟩
  have h : some ten=f fullResult.out := u free10 rfl
  have k : none=f fullResult.out := u (will true) rfl
  cases h.trans k.symm



theorem no_shortcut :
    ¬ ∀ (x : Request) (c : Conditions), claim book x .citation=verified book x .citation c := by
  intro u
  have e : some ten=none := u author10 burden
  cases e

end Dogma.ThirdInKind.Tests
