import Dogma.InnerGiftBook


set_option autoImplicit false
namespace Dogma.InnerGift.Tests
open Replacement

def taskOrder : Item Actor.Order :=
  let z := Actor.instruction false true
  {z with what:={z.what with internalKey:=7}}
def second : Bond := {Actor.buyer with key:=7}
def ledger (inside : Bond) : Book :=
  ⟨commissioned.bond,some ⟨inside,true,false,false,[]⟩,[]⟩
def initial := ledger second
def request (f : Facts) (r : Reason) : Request :=
  ⟨f,f.act,r,f.act.time,.listed,.someValue,{},details⟩
def credit (n : Nat) : DebtCredit := ⟨second,n,8⟩

def ordered (n : Nat) (d : DebtCredit) (z : Item Actor.Order)
    (more : List (Item Actor.Order) := []) : Request :=
  let t := commissioned.t
  let r := {Actor.forDebtor (.money 1) 30 5 n with directions:=z::more}
  request {commissioned with t:={t with frame:=r},own:=some d} (.directed z d)

def two := ordered 100 (credit 100) taskOrder

def giving (n : Nat) : Facts :=
  {initiativePayment n with gift:=some Inner.document.will,independentInterest:=false}
def promise (n : Nat) := {Inner.document with payment:=(giving n).act}
def present (n : Nat) := request (giving n) (.gift (promise n))
def small := present 31


def summary (b : Book) (q : Request) :=
  (step b q).map fun r =>
   (r.after.principal.units,face r.after,r.required,r.quotation.right,
    r.quotation.detail.map (·.acquired.units),r.explanation.right,
    r.explanation.detail.map (·.acquired.units))

theorem oldCollision :
    two.f.bond.deal=17 ∧ second.deal=18 ∧ two.f.bond.key=7 ∧ second.key=7 ∧
    two.f.t.frame.assigned=true ∧ Foreign.must .listed two.f.t=true ∧
    Foreign.taken two.f.t two.f.received=true ∧ two.f.paid=100 ∧
    Actor.aligned two.f.t.frame second=true ∧ Actor.internal two.f.t.frame second=false ∧
    Actor.pairBalances two.f.t.frame second true=none ∧
    Replacement.off two.f (credit 100)=false ∧
    Replacement.internalBalance two.f=none ∧
    solution .quotation two.f=.unreconciled ∧ issue .quotation two.f {} details=none ∧
    Cession.Third.transfer two.f {} details 8=none := by
  repeat' first | apply And.intro | rfl

theorem oldPartialGift :
    Foreign.taken small.f.t true=true ∧ small.f.paid=31 ∧
    Inner.fulfills small.f (promise 31)=false ∧
    solution .explanation small.f=.noTransfer ∧
    solution .quotation small.f=.entitled 31 ∧
    (issue .quotation small.f {} details).map (·.remaining)=some 69 ∧
    Inner.fulfills generous Inner.document=true := by
  repeat' first | apply And.intro | rfl

theorem corrected :
    InnerGift.internalBalance two.f=some (0,0) ∧
    summary initial two=some (0,0,true,.entitled 100,some 100,.noTransfer,none) ∧
    (step initial two).bind (·.quotation.detail) =
      some ⟨20,0,{two.f.bond with creditor:=30},details⟩ ∧
    fulfills small.f (promise 31)=true ∧ InnerGift.internalBalance small.f=none ∧
    summary initial small=some (69,100,false,.entitled 31,some 31,.noTransfer,none) ∧
    (step initial small).bind (·.quotation.detail) =
      some ⟨20,69,{small.f.bond with creditor:=30,units:=31},details⟩ ∧
    summary initial (present 100)=some (0,100,true,.entitled 100,some 100,.noTransfer,none) := by
  repeat' first | apply And.intro | rfl

theorem witnesses :
    (∃ z, Outcome initial two z) ∧ (∃ z, Outcome initial small z) := by
  constructor
  · exact ⟨_,(step_iff ..).mp rfl⟩
  · exact ⟨_,(step_iff ..).mp rfl⟩

def substitute (q : Request) (r : Actor.Frame) :=
  {q with f:={q.f with t:={q.f.t with frame:=r}}}
def changeAct (q : Request) (a : Item Delivery) :=
  substitute q {q.f.t.frame with proposal:=a}
def changeOrder (z : Item Actor.Order) := ordered 100 (credit 100) z
def target (b : Bond) (n : Nat := 100) := ordered 100 ⟨b,n,8⟩ taskOrder

theorem substitution :
    step (ledger {second with source:=111}) two=none ∧
    step initial (target {second with source:=111})=none ∧
    step initial (target {second with basis:=.injury})=none ∧
    step initial (target {second with debtor:=31})=none ∧
    step initial (target {second with creditor:=20})=none ∧
    step initial (target {second with conduct:=.abstain})=none ∧
    step initial (target {second with object:=.money 2})=none ∧
    step initial (ordered 100 {(credit 100) with allocation:=77} taskOrder)=none ∧
    step initial {two with receipt:={two.receipt with uid:=88}}=none ∧
    step initial {two with receipt:={two.receipt with deal:=18}}=none ∧
    step initial {two with receipt:={two.receipt with time:=⟨5,0⟩}}=none ∧
    step initial (substitute two {two.f.t.frame with jobs:=[Actor.staff]})=none ∧
    step initial {two with f:={two.f with received:=false}}=none ∧
    step initial {two with f:={two.f with t:={two.f.t with elsewhereDefective:=true}}}=none ∧
    step initial {two with cut:=⟨5,0⟩}=none := by
  repeat' first | apply And.intro | rfl

def later : Item Actor.Order := {taskOrder with uid:=11,time:=⟨4,3⟩}
def clashing : Item Actor.Order := {later with what:={later.what with internalKey:=9}}
def sameNumber := {second with deal:=17}
def sameOrder := {taskOrder with what:={taskOrder.what with internalDeal:=17}}

theorem orders :
    step initial (changeOrder {taskOrder with what:={taskOrder.what with agreed:=false}})=none ∧
    step initial (changeOrder {taskOrder with what:={taskOrder.what with internalKey:=9}})=none ∧
    step initial (changeOrder {taskOrder with what:={taskOrder.what with internalDeal:=19}})=none ∧
    step initial (changeOrder {taskOrder with what:={taskOrder.what with performer:=31}})=none ∧
    step initial (changeOrder {taskOrder with what:={taskOrder.what with toWhom:=10}})=none ∧
    step initial (changeOrder {taskOrder with time:=⟨5,1⟩})=none ∧
    step initial (changeOrder {taskOrder with time:=⟨5,2⟩})=none ∧
    step initial (changeOrder {taskOrder with uid:=8})=none ∧
    step initial (substitute two {two.f.t.frame with directions:=[]})=none ∧
    step initial (ordered 100 (credit 100) taskOrder [taskOrder])=none ∧
    step initial (ordered 100 (credit 100) taskOrder [clashing])=none ∧
    (step initial (ordered 100 (credit 100) taskOrder [later])).isSome=true ∧
    (step initial (ordered 100 (credit 100) taskOrder [{clashing with time:=⟨6,0⟩}])).isSome=true ∧
    step (ledger sameNumber) (ordered 100 ⟨sameNumber,100,8⟩ sameOrder)=none ∧
    step initial {two with reason:=.independent (credit 100)}=none := by
  repeat' first | apply And.intro | rfl

def changeWill (g : Generosity) : Request :=
  request {(giving 31) with gift:=some g} (.gift {promise 31 with will:=g})
def paper (x : Inner.GiftRecord) := {small with reason:=Reason.gift x}

theorem gifts :
    step initial (paper (promise 100))=none ∧
    step initial (paper {promise 31 with about:={small.f.bond with source:=6}})=none ∧
    step initial (paper {promise 31 with about:={small.f.bond with deal:=18}})=none ∧
    step initial (paper {promise 31 with payment:={small.f.act with uid:=99}})=none ∧
    step initial (paper {promise 31 with id:=8})=none ∧
    step initial (paper {promise 31 with settled:=⟨9,2⟩})=none ∧
    (step initial (paper {promise 31 with settled:=⟨9,1⟩})).isSome=true ∧
    step initial (changeWill {Inner.document.will with beneficiary:=11})=none ∧
    step initial (changeWill {Inner.document.will with performer:=31})=none ∧
    step initial (changeWill {Inner.document.will with debt:=8})=none ∧
    step initial (changeWill {Inner.document.will with assented:=false})=none ∧
    step initial (changeWill {Inner.document.will with intent:=false})=none ∧
    step initial {small with f:={small.f with received:=false}}=none ∧
    step initial {small with f:={small.f with otherCompensation:=1}}=none ∧
    step initial {small with f:={small.f with own:=some (credit 1)}}=none ∧
    step initial {small with reason:=.other}=none ∧
    (step {initial with inside:=none} small).isSome=true := by
  repeat' first | apply And.intro | rfl

def mode (q : Request) (divisible together : Bool) :=
  {q with f:={q.f with t:={q.f.t with divisible:=divisible,allTogether:=together}}}
def restricted (q : Request) := {q with limits:={monetaryPartBan:=true}}
def larger := {second with units:=101}
def smaller := {second with units:=99}
def part := ordered 31 (credit 31) taskOrder
def withTerms := {part with f:={part.f with t:={part.f.t with
  partRules:=[⟨.terms,7,some 5,some 31⟩]}}}
def blocked : Book := {initial with inside:=some ⟨second,false,false,false,[]⟩}
def single : Book := {initial with inside:=some ⟨second,true,true,false,[]⟩}

theorem limits :
    step initial (present 0)=none ∧ step initial (present 101)=none ∧
    step initial (ordered 0 (credit 0) taskOrder)=none ∧
    step initial (ordered 101 (credit 100) taskOrder)=none ∧
    step initial (ordered 100 (credit 0) taskOrder)=none ∧
    step initial (ordered 31 (credit 32) taskOrder)=none ∧
    step initial {part with f:={part.f with otherCompensation:=1}}=none ∧
    step (ledger smaller) (target smaller)=none ∧
    summary (ledger larger) (target larger)=some (0,1,true,.entitled 100,some 100,.noTransfer,none) ∧
    summary initial part=some (69,69,false,.entitled 31,some 31,.noTransfer,none) ∧
    summary initial withTerms=some (69,69,true,.entitled 31,some 31,.noTransfer,none) ∧
    step blocked part=none ∧ step single part=none ∧
    (step blocked small).isSome=true ∧ (step single two).isSome=true ∧
    step initial (mode small false false)=none ∧ step initial (mode small true true)=none ∧
    (step initial (mode (present 100) false true)).isSome=true := by
  repeat' first | apply And.intro | rfl

theorem issueConditions :
    summary initial (restricted small)=some (69,100,false,.entitled 31,none,.noTransfer,none) ∧
    summary initial (restricted two)=summary initial two ∧
    summary initial {small with terms:={details with due:=⟨8,8⟩}}=
      some (69,100,false,.entitled 31,none,.noTransfer,none) ∧
    summary initial {two with terms:={details with security:=some 7}}=
      some (0,0,true,.entitled 100,none,.noTransfer,none) ∧
    summary initial {two with limits:={statutoryBan:=true}}=
      some (0,0,true,.entitled 100,none,.noTransfer,none) ∧
    summary initial {two with limits:={personalBan:=true}}=
      some (0,0,true,.entitled 100,none,.noTransfer,none) ∧
    ((step initial {small with limits:={agreementKeepsSecurity:=true}}).bind
      (·.quotation.detail)).map (·.terms.security)=some none := by
  repeat' first | apply And.intro | rfl

def oldPair := request commissioned (.directed (Actor.instruction false true) ⟨Actor.buyer,100,8⟩)
def own40 := request (paidForSelf 40) (.independent ⟨Actor.buyer,40,8⟩)
def free := request (initiativePayment 31) .other
def indefinite := request {small.f with gift:=none} .other

theorem otherReadings :
    summary (ledger Actor.buyer) oldPair=summary initial two ∧
    summary initial (ordered 100 (credit 40) taskOrder)=
      some (0,60,true,.entitled 100,some 100,.notDetermined,none) ∧
    summary (ledger Actor.buyer) own40=some (0,60,true,.entitled 100,some 100,.notDetermined,none) ∧
    (statement .splitAmount own40.f {} details).right=.entitled 60 ∧
    (statement .indivisibleAct own40.f {} details).right=.noTransfer ∧
    summary initial free=some (69,100,false,.entitled 31,some 31,.entitled 31,some 31) ∧
    summary initial indefinite=some (69,100,false,.entitled 31,some 31,.notDetermined,none) ∧
    step initial (request (Benefit.partialHelp .conflict) .other)=none ∧
    (step initial (request (Benefit.partialHelp .no) .other)).isSome=true := by
  repeat' first | apply And.intro | rfl



def again (id : Key) (n : Nat) : Request :=
  let r := Actor.forDebtor (.money 1) 30 10 n
  let a := {r.proposal with uid:=id}
  let t := {small.f.t with frame:={r with proposal:=a,principal:={r.principal with units:=69}}}
  request {t:=t,received:=true,independentInterest:=true} .other

def twice (id n : Nat) := (step initial part).bind fun r => summary r.after (again id n)

theorem replay :
    (step initial part).bind (fun z => step z.after part)=none ∧
    twice 8 31=none ∧ twice 12 70=none ∧
    twice 12 31=some (38,69,false,.entitled 31,some 31,.entitled 31,some 31) ∧
    twice 12 69=some (0,69,true,.entitled 69,some 69,.entitled 69,some 69) ∧
    (step {initial with principal:={initial.principal with units:=69}} (again 8 31)).isSome=true := by
  repeat' first | apply And.intro | rfl

def duplicated := ledger initial.principal


theorem aliasAttempt :
    clear small.f=true ∧ supported duplicated small.f small.reason=true ∧
    (post duplicated small.f).principal.units=69 ∧ face (post duplicated small.f)=100 ∧
    different duplicated=false ∧ step duplicated small=none ∧
    different initial=true ∧ (step initial small).isSome=true := by
  repeat' first | apply And.intro | rfl

def fake (a : Item Delivery) := {changeAct two a with receipt:=a}
def swapped (b : Bond) := step (ledger b) (target b)

theorem coherentSubstitutions :
    step initial (fake {two.f.act with deal:=18})=none ∧
    step initial (fake {two.f.act with what:={two.f.act.what with forKey:=9}})=none ∧
    step initial (fake {two.f.act with what:={two.f.act.what with giver:=10}})=none ∧
    step initial (fake {two.f.act with what:={two.f.act.what with recipient:=30}})=none ∧
    step initial (fake {two.f.act with what:={two.f.act.what with object:=.money 2}})=none ∧
    step initial (fake {two.f.act with uid:=22})=none ∧
    swapped {second with debtor:=31}=none ∧ swapped {second with creditor:=20}=none ∧
    swapped {second with conduct:=.abstain}=none ∧ swapped {second with object:=.money 2}=none ∧
    swapped {second with deal:=19}=none ∧ swapped {second with key:=8}=none ∧
    step initial {part with reason:=.directed taskOrder (credit 30)}=none := by
  repeat' first | apply And.intro | rfl

def withinDeal := {Actor.buyer with deal:=17}
def sameDeal := ordered 100 ⟨withinDeal,100,8⟩
  {sameOrder with what:={sameOrder.what with internalKey:=9}}

theorem scope :
    Foreign.Commission.ordinary sameDeal.f.t withinDeal=false ∧
    Replacement.internalBalance sameDeal.f=some (0,0) ∧
    summary (ledger withinDeal) sameDeal=summary initial two ∧
    Foreign.must .listed small.f.t=false ∧ Foreign.taken small.f.t true=true ∧
    Foreign.taken (mode small false false).f.t true=true ∧
    admissible (mode small false false).f=false ∧
    InnerGift.fulfills (mode small false false).f (promise 31)=false ∧
    Foreign.taken {two.f.t with elsewhereDefective:=true} true=true := by
  repeat' first | apply And.intro | rfl

def refs : Competition.Attach.Inventory :=
  let a := Competition.Book.cover
  ⟨initial.principal,details.due,true,
    [{a with term:={key:=55},kind:=.creditInterest,amount:=none},a]⟩
def audited (q : Request) (i : Competition.Attach.Inventory) :=
  Competition.Attach.audit .quotation (surface q.f) q.limits q.terms i

theorem inventoryCases :
    audited two refs=(step initial two).bind (·.quotation.detail) ∧
    audited small refs=(step initial small).bind (·.quotation.detail) ∧
    audited two {refs with debt:={initial.principal with source:=111}}=none ∧
    audited small {refs with complete:=false}=none ∧
    audited small {refs with entries:=[Competition.Book.cover]}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.InnerGift.Tests
