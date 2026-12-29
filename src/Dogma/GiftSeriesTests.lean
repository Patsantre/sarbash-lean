import Dogma.GiftSeries
import Dogma.InnerGiftTests



set_option autoImplicit false
namespace Dogma.GiftSeries.Tests
open Replacement InnerGift

def principal (n : Nat) := {InnerGift.Tests.initial.principal with units:=n}
def debt (n : Nat) := {InnerGift.Tests.second with units:=n}
def start (n : Nat) : Book := {InnerGift.Tests.ledger (debt n) with principal:=principal 10}
def terms := {details with due:=⟨7,0⟩}

def input (left paid id day : Nat) (ev : Evidence := .unknown) : Request :=
  let fr := Actor.forDebtor (.money 1) 30 day paid
  let a := {fr with principal:=principal left,proposal:={fr.proposal with uid:=id}}
  let t : Foreign.Tender := {frame:=a,due:=terms.due,assistance:=[Foreign.localHelp ev]}
  let f : Facts := {t,received:=true}
  ⟨f,f.act,.other,f.act.time,.listed,.someValue,{},terms⟩

def debitAt (q : Request) (face n : Nat) :=
  let d : DebtCredit := ⟨debt face,n,q.f.act.uid⟩
  let z := InnerGift.Tests.taskOrder
  let t := {q.f.t with frame:={q.f.t.frame with directions:=[z]}}
  {q with f:={q.f with t,own:=some d},reason:=.directed z d}

def one (e : Evidence) := debitAt (input 10 4 41 5 e) 10 3
def two (e : Evidence) := debitAt (input 6 6 42 6 e) 7 5
def localPair (q r : Request) (m k : Benefit.Meaning) :=
  (record (start 10) q m).bind fun x => (record x.after r k).map fun y =>
    (x.after.principal.units,face x.after,y.after.principal.units,face y.after,
     y.after.history.map Item.uid)

def summary (q r : Request) :=
  let result := inspect (start 10) q r
  (result.1.map (fun x => (x.1.after.principal.units,x.2.after.principal.units,
    x.2.after.history.map Item.uid,x.1.quotation.detail.map (·.acquired.units),
    x.2.quotation.detail.map (·.acquired.units))),result.2.map Prod.fst)

theorem noCommonBenefit :
    localPair (one .yes) (two .no) .someValue .equivalent=some (6,7,0,2,[41,42]) ∧
    summary (one .yes) (two .no)=(some (6,0,[41,42],some 4,some 6),[]) ∧
    (∀ m, run (start 10) (one .yes) (two .no) m=none) ∧
    ¬∃ m z w, Series (start 10) (one .yes) (two .no) m z w := by
  refine ⟨rfl,rfl,fun m => ?_,(empty_iff ..).mp rfl⟩
  cases m <;> rfl

theorem switch :
    summary (one .yes) (two .yes)=(some (6,0,[41,42],some 4,some 6),[.someValue]) ∧
    summary (one .no) (two .no)=(some (6,0,[41,42],some 4,some 6),[.equivalent]) ∧
    summary (one .unknown) (two .unknown)=
      (some (6,0,[41,42],some 4,some 6),[.someValue,.equivalent]) ∧
    summary (one .conflict) (two .unknown)=(some (6,0,[41,42],some 4,some 6),[]) ∧
    summary (one .yes) (choose .equivalent (two .no))=summary (one .yes) (two .no) ∧
    (∃ x y, Series (start 10) (one .yes) (two .yes) .someValue x y) ∧
    (∃ x y, Series (start 10) (one .no) (two .no) .equivalent x y) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,⟨_,_,(run_iff ..).mp rfl⟩,⟨_,_,(run_iff ..).mp rfl⟩⟩

def first := debitAt (input 10 4 41 5) 10 4
def last := debitAt (input 6 6 42 6) 6 6
def triangle (n : Nat) :=
  (run (start n) (debitAt (input 10 4 41 5) n 4)
    (debitAt (input 6 6 42 6) (n-4) 6) .someValue).map fun x =>
    (x.2.after.principal.units,face x.2.after,x.2.after.principal.answer.against,
     x.1.quotation.right,x.2.quotation.right,x.1.explanation.right,x.2.explanation.right)

theorem twoDebts :
    triangle 10=some (0,0,10,.entitled 4,.entitled 6,.noTransfer,.noTransfer) ∧
    triangle 11=some (0,1,10,.entitled 4,.entitled 6,.noTransfer,.noTransfer) ∧
    triangle 9=none ∧
    Replacement.internalBalance first.f=none ∧
    InnerGift.internalBalance first.f=some (6,6) ∧
    Cession.Third.transfer first.f {} terms 41=none ∧
    law first true=some ⟨20,6,{principal 4 with creditor:=30},terms⟩ ∧
    (record (start 10) first .someValue).map Row.toResult=step (start 10) first := by
  repeat' first | apply And.intro | rfl

def offer (q : Request) (id : Key) (intent consent : Bool) :=
  let w : Generosity := ⟨30,10,7,intent,consent⟩
  let g : Inner.GiftRecord := ⟨id,q.f.bond,q.f.act,⟨q.f.act.time.day,0⟩,w⟩
  {q with f:={q.f with gift:=some w},reason:=.gift g}

def giving (consent : Bool) :=
  let q := input 10 10 51 5
  offer {q with f:={q.f with t:={q.f.t with assistance:=[]}}} 50 true consent
def disputed := giving false
def completed := giving true

def atBank (b : Book) (q : Request) :=
  (cash (outside b) q).map fun t =>
    (t.after.principal.units,t.required,t.quotation.right,t.quotation.detail.map (·.acquired.units))

def receipt (b : Book) (q : Request) :=
  (record b q .someValue).map fun t =>
    (t.after.principal.units,face t.after,t.gift,t.quotation.right,
     t.quotation.detail.map (·.acquired.units),t.explanation.right,t.explanation.detail.map (·.acquired.units))

theorem ten :
    disputed.receipt=completed.receipt ∧ disputed.f.t=completed.f.t ∧
    law disputed true=some ⟨20,0,{principal 10 with creditor:=30},terms⟩ ∧
    law disputed false=none ∧ Cession.Third.transfer disputed.f {} terms 51=none ∧
    solution .quotation disputed.f=.unreconciled ∧ step (start 10) disputed=none ∧
    atBank (start 10) disputed=some (0,false,.entitled 10,some 10) ∧
    atBank (start 10) disputed=atBank (start 10) completed ∧
    receipt (start 10) disputed=some (0,10,.intended,.entitled 10,some 10,.unreconciled,none) ∧
    receipt (start 10) completed=some (0,10,.given,.entitled 10,some 10,.noTransfer,none) ∧
    (∃ z, Entry (start 10) disputed .someValue z) ∧
    (∃ z, Entry (start 10) completed .someValue z) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨_,(record_iff ..).mp rfl⟩,⟨_,(record_iff ..).mp rfl⟩⟩

def part (consent : Bool) := offer (input 100 10 51 5) 50 true consent
def bank := InnerGift.Tests.initial

theorem agreement (i s : Bool) :
    let q := offer (input 100 10 51 5) 50 i s
    atBank bank q=some (90,false,.entitled 10,some 10) ∧
    attempt q=(i && !s) ∧ (record bank q .someValue).isSome=i ∧
    (step bank q).isSome=(i && s) := by
  cases i <;> cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem partialGift :
    receipt bank (part false)=some (90,100,.intended,.entitled 10,some 10,.unreconciled,none) ∧
    receipt bank (part true)=some (90,100,.given,.entitled 10,some 10,.noTransfer,none) ∧
    receipt bank (InnerGift.Tests.present 31)=
      some (69,100,.given,.entitled 31,some 31,.noTransfer,none) ∧
    receipt bank InnerGift.Tests.two=
      some (0,0,.other,.entitled 100,some 100,.noTransfer,none) ∧
    atBank bank {part false with limits:={monetaryPartBan:=true}}=some (90,false,.entitled 10,none) ∧
    atBank (start 10) {disputed with limits:={monetaryPartBan:=true}}=
      some (0,false,.entitled 10,some 10) ∧
    atBank (start 10) {disputed with limits:={personalBan:=true}}=some (0,false,.entitled 10,none) ∧
    atBank (start 10) {disputed with terms:={terms with security:=some 7}}=
      some (0,false,.entitled 10,none) ∧
    atBank (start 10) {disputed with terms:={terms with due:=⟨7,1⟩}}=
      some (0,false,.entitled 10,none) := by
  repeat' first | apply And.intro | rfl

def free (q : Request) (cover : Nat) :=
  {q with f:={q.f with independentInterest:=true,otherCompensation:=cover}}

def voices (q : Request) :=
  (record (start 10) q .someValue).map fun z =>
    [Reading.quotation,.explanation,.splitAmount,.indivisibleAct].map fun v =>
      ((z.read v).right,(z.read v).detail.map (·.acquired.units))

theorem fourReadings :
    voices (free (input 10 10 51 5) 0)=
      some [(.entitled 10,some 10),(.entitled 10,some 10),(.entitled 10,some 10),(.entitled 10,some 10)] ∧
    voices (free (input 10 10 51 5) 4)=
      some [(.entitled 10,some 10),(.notDetermined,none),(.entitled 6,some 6),(.noTransfer,none)] ∧
    voices {free (input 10 10 51 5) 4 with limits:={monetaryPartBan:=true}}=
      some [(.entitled 10,some 10),(.notDetermined,none),(.entitled 6,none),(.noTransfer,none)] ∧
    voices completed=some [(.entitled 10,some 10),(.noTransfer,none),(.noTransfer,none),(.noTransfer,none)] ∧
    voices disputed=some [(.entitled 10,some 10),(.unreconciled,none),(.unreconciled,none),(.unreconciled,none)] ∧
    voices (input 10 10 51 5)=
      some [(.entitled 10,some 10),(.notDetermined,none),(.notDetermined,none),(.notDetermined,none)] := by
  repeat' first | apply And.intro | rfl

def chief (e : Evidence) := free (input 10 4 41 5 e) 3
def tail (e : Evidence) := free (input 6 6 42 6 e) 5
def reads (v : Reading) :=
  (answers (start 10) (chief .yes) (tail .yes) v).map fun s =>
    (s.1,s.2.1.right,s.2.1.detail.map (·.acquired.units),s.2.2.right,s.2.2.detail.map (·.acquired.units))

theorem sameReading :
    reads .quotation=[(.someValue,.entitled 4,some 4,.entitled 6,some 6)] ∧
    reads .explanation=[(.someValue,.notDetermined,none,.notDetermined,none)] ∧
    reads .splitAmount=[(.someValue,.entitled 1,some 1,.entitled 1,some 1)] ∧
    reads .indivisibleAct=[(.someValue,.noTransfer,none,.noTransfer,none)] ∧
    (∀ v, reads v≠[(.someValue,.entitled 4,some 4,.entitled 1,some 1)]) := by
  refine ⟨rfl,rfl,rfl,rfl,fun v => ?_⟩
  cases v <;> decide

def donated (agree : Bool) := offer (input 6 6 42 6 .no) 57 true agree
def ending (q : Request) :=
  (run (start 10) first q .someValue).map fun v =>
    (v.2.after.principal.units,face v.2.after,v.2.after.history.map Item.uid,
      v.2.gift,v.2.quotation.detail.map (·.acquired.units),v.2.explanation.right)

theorem oneHistory :
    ending last=some (0,0,[41,42],.other,some 6,.noTransfer) ∧
    ending (donated false)=some (0,6,[41,42],.intended,some 6,.unreconciled) ∧
    ending (donated true)=some (0,6,[41,42],.given,some 6,.noTransfer) ∧
    payments (outside (start 10)) first (donated false)=payments (outside (start 10)) first (donated true) ∧
    (∃ x y, Series (start 10) first (donated false) .someValue x y) ∧
    (∃ x y, Series (start 10) first (donated true) .someValue x y) := by
  exact ⟨rfl,rfl,rfl,rfl,⟨_,_,(run_iff ..).mp rfl⟩,⟨_,_,(run_iff ..).mp rfl⟩⟩


theorem noInference :
    ¬∃ infer : Option (Receipt × Receipt) → Stage,
      ∀ q z w, Series (start 10) first q .someValue z w →
        infer (payments (outside (start 10)) first q)=w.gift := by
  rintro ⟨infer,u⟩
  obtain ⟨x,y,h⟩ := oneHistory.2.2.2.2.1
  obtain ⟨s,t,k⟩ := oneHistory.2.2.2.2.2
  have p := u _ _ _ h
  rw [oneHistory.2.2.2.1,u _ _ _ k] at p
  have ad : y.gift=.intended := (intended_iff h.steps.2).mpr ((attempt_iff _).mp rfl)
  obtain ⟨_,_,_,_,_,mark,_⟩ := k.2.2
  have id : t.gift=.given := mark.symm.trans rfl
  rw [ad,id] at p
  contradiction

def delayed :=
  {last with f:={last.f with t:={last.f.t with due:=⟨8,0⟩}},terms:={terms with due:=⟨8,0⟩}}
def changed := {last with terms:={terms with interestTerms:=some 56}}
def afterFirst := post (start 10) first.f

theorem substitutions :
    (step afterFirst delayed).isSome=true ∧ (step afterFirst changed).isSome=true ∧
    versions (start 10) first delayed=[] ∧ versions (start 10) first changed=[] ∧
    ending (debitAt (input 6 6 41 6) 6 6)=none ∧
    ending (debitAt (input 6 6 42 5) 6 6)=none ∧
    ending (debitAt (input 10 6 42 6) 6 6)=none ∧
    ending (debitAt (input 6 6 42 6) 10 6)=none ∧
    ending (debitAt (input 6 7 42 6) 6 6)=none ∧
    ending {last with receipt:={last.receipt with uid:=52}}=none ∧
    ending {last with parties:=.examples}=none ∧
    ending {last with cut:=⟨6,0⟩}=none ∧
    ending {donated false with reason:=disputed.reason}=none ∧
    ending {donated false with reason:=.other}=none ∧
    ending {donated false with f:={(donated false).f with otherCompensation:=1}}=none ∧
    ending {donated false with f:={(donated false).f with received:=false}}=none := by
  repeat' first | apply And.intro | rfl

def tamper (g : Inner.GiftRecord) := {disputed with reason:=.gift g}
def paper : Inner.GiftRecord :=
  ⟨50,principal 10,disputed.receipt,⟨5,0⟩,⟨30,10,7,true,false⟩⟩
def wrong := {paper with will:={paper.will with beneficiary:=11}}
def wrongTarget := {tamper wrong with f:={disputed.f with gift:=some wrong.will}}

theorem forged :
    tamper paper=disputed ∧
    receipt (start 10) (tamper {paper with id:=51})=none ∧
    receipt (start 10) (tamper {paper with settled:=⟨5,2⟩})=none ∧
    receipt (start 10) (tamper {paper with about:={principal 10 with deal:=18}})=none ∧
    receipt (start 10) (tamper {paper with payment:={paper.payment with uid:=99}})=none ∧
    receipt (start 10) wrongTarget=none ∧
    atBank (start 10) wrongTarget=atBank (start 10) disputed ∧
    atBank (start 10) {disputed with f:={disputed.f with received:=false}}=none ∧
    atBank (start 10) (input 10 0 51 5)=none ∧ atBank (start 10) (input 10 11 51 5)=none ∧
    atBank bank (InnerGift.Tests.mode (part false) true true)=none := by
  repeat' first | apply And.intro | rfl

def withRule :=
  let q := offer (input 100 31 62 8) 63 true true
  {q with f:={q.f with t:={q.f.t with partRules:=[⟨.terms,7,some 8,some 31⟩]}}}

def refs (n : Nat) : Competition.Attach.Inventory :=
  {InnerGift.Tests.refs with debt:=principal n,due:=terms.due}

theorem boundary1357 :
    atBank bank withRule=some (69,true,.entitled 31,some 31) ∧
    receipt bank withRule=some (69,100,.given,.entitled 31,some 31,.noTransfer,none) ∧
    InnerGift.Tests.audited withRule (refs 100)=some ⟨20,69,{principal 31 with creditor:=30},terms⟩ ∧
    InnerGift.Tests.audited withRule {refs 100 with complete:=false}=none ∧
    InnerGift.Tests.audited first (refs 10)=some ⟨20,6,{principal 4 with creditor:=30},terms⟩ ∧
    InnerGift.Tests.audited completed (refs 10)=some ⟨20,0,{principal 10 with creditor:=30},terms⟩ ∧
    InnerGift.Tests.audited disputed (refs 10)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.GiftSeries.Tests
