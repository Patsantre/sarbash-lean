import Dogma.AttachedDefence
import Dogma.PleaBargainTests

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 7500000
namespace Dogma.AttachedDefence.Tests
open Personal.Plea.Bargain
open Personal.Plea.Bargain.Tests (sale sent contract got clause restricted ask)
open Personal.Promise.Window (names)
open Obligations.Surety (DebtorPosition)

def x := sent 69
def debt := money x
def file (h : History) (paper who : Nat) (what : Relief) (amount : Nat) : File :=
  ⟨h,paper,⟨debt,method what,who,1,7,11⟩,⟨200,paper,⟨5,0⟩,⟨debt,1,who,what,amount⟩⟩⟩

def attempt (f : File) (a : Papers) (n := 1) (s := DebtorPosition.silent) :=
  run f a s (some (notice f n)) (later f)
def effect (f : File) (d z : Nat) : Option Answer :=
  some ⟨f.call,1,.exercised,1,d,z⟩
def idle (f : File) (k : Nat) : Option Answer :=
  some ⟨f.call,k,.ineffective,0,0,f.call.what.amount⟩

def sure := file x 100 2 .collect 70
def promise : Papers := .surety names clause
def lower := file x 100 2 .collect 40
def wrongDebt := {names with guaranty:={names.guaranty with scope:=.specified 9}}
def barred := Personal.Plea.Catalogue.ban true

theorem margin :
    ask x 0=some ⟨8,0,1,true,70⟩ ∧ ask x 1=some ⟨8,1,1,true,69⟩ ∧
    ask x 2=none ∧ ask (sent 70) 1=none ∧ ask x 1 .silent .combined wrongDebt=none ∧
    run sure promise .silent none (later sure)=some ⟨sure.call,1,.openCall,0,0,70⟩ ∧
    attempt sure promise 0=idle sure 1 ∧ attempt sure promise 1=effect sure 1 69 ∧
    attempt sure promise 2=idle sure 1 ∧
    attempt (file (sent 70) 100 2 .collect 70) promise=idle sure 0 ∧
    attempt sure (.surety wrongDebt clause)=none := by
  repeat' first | apply And.intro | rfl

theorem admission :
    attempt sure promise 1 .admittedDebt=effect sure 1 69 ∧
    attempt sure promise 1 .waivedObjections=effect sure 1 69 ∧
    attempt sure (.surety names barred) 1 .admittedDebt=effect sure 1 69 ∧
    submit x names .clause barred .admittedDebt 1=none ∧
    attempt lower (.surety restricted clause)=effect lower 0 40 ∧
    attempt sure (.surety restricted clause)=none := by
  repeat' first | apply And.intro | rfl

def lot (who : Person) : Backing.Asset.Fund := ⟨81,who,1,11,7,true,90⟩
def mortgage (who : Person) : Mortgage :=
  let z : Backing.Assent.Thing.Clause := ⟨⟨debt,who,"mortgage",101,80⟩,81⟩
  ⟨lot who,z,[⟨14,11,⟨2,1⟩,(who,z)⟩,⟨15,11,⟨2,2⟩,(1,z)⟩],true,true,true⟩
def land := file x 101 2 (.realise 81) 70
def ownLand := file x 101 0 (.realise 81) 70
def store : Custody :=
  ⟨lot 0,⟨14,11,⟨2,1⟩,⟨102,0,1,.thing 81,1⟩⟩,0,none,.yes⟩
def objectCall := file x 102 0 (.hold 81) 70

theorem assets :
    attempt land (.pledge (mortgage 2))=effect land 1 69 ∧
    attempt ownLand (.pledge (mortgage 0))=effect ownLand 1 69 ∧
    attempt land (.pledge (mortgage 0))=none ∧
    attempt land (.pledge {mortgage 2 with certified:=false})=none ∧
    attempt land (.pledge {mortgage 2 with signatures:=(mortgage 2).signatures.take 1})=none ∧
    attempt objectCall (.retention store)=effect objectCall 1 69 ∧
    attempt objectCall (.retention {store with released:=some ⟨5,0⟩})=none ∧
    attempt objectCall (.retention {store with toBeReturnedTo:=2})=none ∧
    attempt objectCall (.retention {store with fund:=lot 2})=none ∧
    attempt land (.retention store)=none := by
  repeat' first | apply And.intro | rfl

def agreedRate : Forfeit.Writing.Offer :=
  ⟨⟨0,true⟩,⟨1,true⟩,[(debt,.delay)],.signed,.signed,true,⟨0,100,none⟩,true⟩
def late : Delay := ⟨.pact agreedRate .yes,⟨10,103,⟨5,0⟩,(debt,0)⟩,⟨2,0⟩⟩
def law : Forfeit.Law.Statute := ⟨debt,.delay,agreedRate.tariff,.unknown⟩
def pen := file x 103 0 .accrue 7000

def goodFaith (n : Nat) : Earnest.Paper.Folder :=
  let w : Earnest.Paper.Wording := ⟨104,11,0,1,n,.earnest⟩
  ⟨⟨11,0,1,70,⟨4,0⟩⟩,⟨11,0,1,true,⟨2,3⟩,n⟩,w,
    [⟨w,0,true,⟨2,1⟩⟩,⟨w,1,true,⟨2,2⟩⟩],none,0,
    [⟨11,0,⟨2,1⟩,true⟩,⟨11,1,⟨2,2⟩,true⟩]⟩
def defaulted : UnpaidPrice := ⟨⟨15,11,0,true,⟨5,0⟩,0⟩,debt⟩
def keep (n : Nat) := file x 104 0 .keep n

theorem incentives :
    attempt pen (.penalty late)=effect pen 100 6900 ∧
    attempt pen (.penalty {late with rate:=.law law})=effect pen 100 6900 ∧
    attempt pen (.penalty {late with rate:=.law {law with cause:=.quality}})=none ∧
    attempt pen (.penalty {late with rate:=.pact {agreedRate with form:=.oral} .yes})=none ∧
    attempt pen (.penalty {late with liability:={late.liability with what:=(debt,2)}})=none ∧
    attempt (keep 69) (.earnest (goodFaith 69) defaulted)=effect (keep 69) 69 0 ∧
    attempt (keep 10) (.earnest (goodFaith 10) defaulted)=effect (keep 10) 0 10 ∧
    attempt (keep 69) (.earnest {goodFaith 69 with marks:=[]} defaulted)=none ∧
    attempt (keep 69) (.earnest (goodFaith 69) {defaulted with liable:=1})=none ∧
    attempt (keep 69) (.earnest {goodFaith 69 with
      payment:={(goodFaith 69).payment with sum:=0}} defaulted)=none := by
  repeat' first | apply And.intro | rfl

def fund : Reserve.File :=
  ⟨⟨true,105,0,1,.money 1,7,27,⟨6,0⟩⟩,⟨105,0,1,.money 1,⟨2,1⟩,90⟩,
    ⟨7,0,1,.money 1,70,.payment⟩,⟨2,0⟩,false,⟨105,27,⟨5,0⟩⟩,none⟩
def draw := file x 105 0 .draw 70
theorem moneyFund :
    attempt draw (.reserve fund)=effect draw 1 69 ∧
    attempt draw (.reserve {fund with trigger:={fund.trigger with event:=28}})=none ∧
    attempt draw (.reserve {fund with funding:={fund.funding with sent:=0}})=none ∧
    attempt draw (.reserve {fund with due:={fund.due with basis:=.penalty}})=none ∧
    attempt draw (.reserve {fund with pact:={fund.pact with agreed:=false}})=none := by
  repeat' first | apply And.intro | rfl

def guaranteeText : Guarantee.Certificate.Paper :=
  ⟨{Guarantee.bankDoc with
      principal:=some 0,secured:=some 7,quantity:=some (.fixed 70),
      relatedAgreements:=[11]},none⟩
def bank : Bank :=
  ⟨guaranteeText,[Guarantee.Issuance.sealed guaranteeText],Guarantee.Intake.sent,
    ⟨5,7,0,3,⟨1,0⟩,1,1,11⟩,⟨1,1⟩,14,20,.yes⟩
def bankDemand := file x 5 3 (.honour 14) 70

theorem control :
    fits bankDemand (.guarantee bank)=true ∧
    Guarantee.Autonomy.Pleas.mayUse .borrowed guaranteeText (point bankDemand)=true ∧
    Guarantee.Autonomy.Pleas.mayUse .text guaranteeText (point bankDemand)=false ∧
    attempt bankDemand (.guarantee bank)=idle bankDemand 0 ∧
    attempt bankDemand (.guarantee bank) 1 .admittedDebt=idle bankDemand 0 ∧
    attempt bankDemand (.guarantee {bank with issue:=Guarantee.Intake.inFile})=none ∧
    attempt bankDemand (.guarantee {bank with seals:=[]})=none ∧
    attempt bankDemand (.guarantee {bank with order:={bank.order with debt:=8}})=none := by
  repeat' first | apply And.intro | rfl

def movable : Conveyance :=
  let z : Backing.Assent.Thing.Clause := ⟨⟨debt,0,"transfer of title",106,70⟩,82⟩
  ⟨z,[⟨14,11,⟨2,1⟩,(0,z)⟩,⟨15,11,⟨2,2⟩,(1,z)⟩],
    ⟨16,11,⟨2,3⟩,⟨7,0,1,.thing 82,1⟩⟩,.yes⟩
def property := file x 106 0 (.appropriate 82) 1

def assignedRight : Factoring :=
  ⟨⟨"factor",107,⟨1,1⟩,.yes⟩,
    ⟨⟨88,23,24,.agreement,4,0,.doAct,.money 1,80⟩,.ordinary,⟨⟨3,9⟩,none,none⟩⟩,
    ⟨107,23,88,4,0,1,⟨2,1⟩⟩,⟨0,1,true,true,80⟩,true,
    ⟨45,23,⟨4,0⟩,⟨88,4,1,.money 1,80⟩⟩,debt,107⟩
def proceeds := file x 107 0 (.applyProceeds 88) 70

theorem openExamples :
    attempt property (.title movable)=effect property 0 1 ∧
    attempt property (.title {movable with votes:=[]})=none ∧
    attempt property (.title {movable with hand:={movable.hand with deal:=12}})=none ∧
    attempt proceeds (.factor assignedRight)=effect proceeds 1 69 ∧
    attempt proceeds (.factor {assignedRight with pact:={assignedRight.pact with willTake:=false}})=none ∧
    attempt proceeds (.factor {assignedRight with source:={assignedRight.source with confirmed:=.unknown}})=none ∧
    attempt proceeds (.factor {assignedRight with proceeds:={assignedRight.proceeds with
      what:={assignedRight.proceeds.what with recipient:=0}}})=none := by
  repeat' first | apply And.intro | rfl

def letter := notice sure 1
def change (b : Statement) : Letter := {letter with what:=b}
def answer (l : Letter) (t := later sure) := run sure promise .silent (some l) t
def exemptSale : History :=
  let base := contract sale 70 true
  {base with record:={base.record with events:=[got 69]}}

theorem challenges :
    answer letter=effect sure 1 69 ∧
    answer (change {letter.what with inNameOf:=0})=idle sure 1 ∧
    answer (change {letter.what with debtor:=9})=idle sure 1 ∧
    answer (change {letter.what with author:=9,inNameOf:=9})=idle sure 1 ∧
    answer (change {letter.what with toParty:=9})=idle sure 1 ∧
    answer (change {letter.what with ground:={goods x with creditor:=9}})=idle sure 1 ∧
    answer (change {letter.what with answers:={sure.call with uid:=9}})=idle sure 1 ∧
    answer (change {letter.what with answers:=lower.call})=idle sure 1 ∧
    answer (change {letter.what with action:=⟨.stop,1⟩})=idle sure 1 ∧
    answer (change {letter.what with received:=none})=idle sure 1 ∧
    answer (change {letter.what with received:=some ⟨6,1⟩})=idle sure 1 ∧
    answer (change {letter.what with received:=some ⟨6,1⟩}) ⟨6,1⟩=effect sure 1 69 ∧
    answer {letter with time:=⟨5,0⟩}=idle sure 1 ∧
    answer letter ⟨4,9⟩=none := by
  repeat' first | apply And.intro | rfl

theorem noShortcut :
    attempt {sure with relation:={sure.relation with deal:=12}} promise=none ∧
    attempt {sure with relation:={sure.relation with main:={debt with source:=55}}} promise=none ∧
    attempt {sure with call:={sure.call with what:={sure.call.what with against:=9}}} promise=none ∧
    attempt {sure with call:={sure.call with what:={sure.call.what with
      main:={debt with key:=9}}}} promise=none ∧
    attempt {sure with sale:={x with supplyDay:=4}} promise=none ∧
    attempt {sure with sale:={x with record:={x.record with events:=[got 69,got 69]}}} promise=none ∧
    attempt {sure with sale:=exemptSale} promise=idle sure 0 ∧
    attempt land (.pledge (mortgage 2)) 1 .admittedDebt=none ∧
    attempt land (.pledge (mortgage 2)) 1 .silent=effect land 1 69 := by
  repeat' first | apply And.intro | rfl


def directAct (n : Nat) (who := 0) (how := Exchange.Remedy.abandon) : PartialExchange.Act :=
  ⟨⟨how,⟨301,11,⟨6,0⟩,⟨who,1,7⟩⟩⟩,n⟩
def directResult (f : File) (a : Papers) (p : PartialExchange.Act) :=
  PartialExchange.effect (ledger f a) p ⟨6,1⟩

theorem priceNotPromise :
    directResult sure promise (directAct 1)=some ⟨69,0,1⟩ ∧
    directResult sure promise (directAct 1 0 .suspend)=some ⟨69,1,0⟩ ∧
    directResult sure promise (directAct 1 2)=none ∧
    directResult sure promise (directAct 2)=none ∧
    directResult (keep 69) (.earnest (goodFaith 69) defaulted) (directAct 1)=some ⟨0,0,1⟩ ∧
    directResult bankDemand (.guarantee bank) (directAct 1)=some ⟨69,0,1⟩ ∧
    attempt bankDemand (.guarantee bank)=idle bankDemand 0 := by
  repeat' first | apply And.intro | rfl

def seven : List (File × Papers) :=
  [(pen,.penalty late),(land,.pledge (mortgage 2)),(objectCall,.retention store),
   (sure,promise),(bankDemand,.guarantee bank),(keep 69,.earnest (goodFaith 69) defaulted),
   (draw,.reserve fund)]

def observed (v : File × Papers) :=
  let (f,a) := v
  let p := directAct 1
  fits f a && (f.sale==x) &&
    PartialExchange.notice (ledger f a) p ⟨6,1⟩ &&
    PartialExchange.read (ledger f a) p.time==some (sums f a) &&
    (nowAt f).earlier p.time &&
    right f a .silent==some (if method (relief a)=Obligations.Security.Method.independentGuarantee then 0 else 1)

theorem witnesses :
    seven.map (fun v => method (relief v.2))=Backing.methods ∧ seven.all observed=true := by
  constructor <;> rfl




theorem allNamed (m : Obligations.Security.Method) (u : m ∈ Backing.methods) :
    ∃ f a, f.sale=x ∧ method (relief a)=m ∧ Admissible f a ∧
      SameSale f a (directAct 1) ⟨6,1⟩ ∧
      (∃ e, directResult f a (directAct 1)=some e ∧ e.extinguished=1) ∧
      ∀ n, (∃ l t y, l.what.action.size=n ∧ run f a .silent (some l) t=some y ∧
        y.outcome=.exercised) ↔ m≠.independentGuarantee ∧ n=1 := by
  rw [←witnesses.1] at u
  obtain ⟨⟨f,a⟩,i,rfl⟩ := List.mem_map.mp u
  have z := List.all_eq_true.mp witnesses.2 _ i
  simp only [observed,Bool.and_eq_true,beq_iff_eq,admissible,PartialExchange.notice_iff,
    PartialExchange.read_iff,and_assoc] at z
  obtain ⟨h,b,j,k,r,d⟩ := z
  have same : SameSale f a (directAct 1) ⟨6,1⟩ := ⟨j,rfl,r,k⟩
  refine ⟨f,a,b,rfl,h,same,?_,?_⟩
  · have g : 1 ≤ unpaid f a := by
      cases a with
      | earnest q w =>
        have l := (face _ _ h).1
        obtain ⟨_,_,_,_,_,_,_,_,_,qsmall,_⟩ := (show Retain f q w from l)
        simp only [unpaid,price];omega
      | _ => simp only [unpaid,price,b];decide
    refine ⟨⟨unpaid f a-1,0,1⟩,(buyerEffect _ _ _ _ _ h same).mpr
      ⟨by decide,by rw [b]; exact Nat.le_refl 1,g,rfl⟩,rfl⟩
  · intro n
    rw [possible_iff,←transfer,d]
    by_cases z : method (relief a)=Obligations.Security.Method.independentGuarantee <;>
      simp [z] <;> omega

def changedTitle : Conveyance :=
  let c := {movable.terms with proposal:={movable.terms.proposal with limit:=0}}
  {movable with terms:=c,votes:=movable.votes.map (fun v => {v with what:=(v.what.1,c)})}
def changedTransfer := {assignedRight with move:={assignedRight.move with id:=999}}



theorem substitution :
    fits property (.title changedTitle)=false ∧ fits proceeds (.factor changedTransfer)=false ∧
    fits (keep 69) (.earnest (goodFaith 69) {defaulted with principal:=goods x})=false ∧
    fits (keep 69) (.earnest (goodFaith 69) {defaulted with established:=⟨4,1⟩})=false ∧
    fits pen (.penalty {late with rate:=.pact {agreedRate with
      subject:=[({debt with key:=9},.delay)]} .yes})=false := by
  repeat' first | apply And.intro | rfl
end Dogma.AttachedDefence.Tests
