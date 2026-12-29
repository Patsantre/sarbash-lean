import Dogma.OffsetAcquired
import Dogma.WindupSurety
set_option autoImplicit false




namespace Dogma.Joined
open Cession Offset

structure Debt where
  key : Key
  deal : Deal
  currency : Key
  debtor : Person
  lender : Person
  amount : Nat
  due : Moment

structure Security where
  key : Key
  provider : Person
  limit : Nat
  opens : Moment
  expires : Moment

structure Assignment where
  buyer : Person
  date : Moment
  sender : Person
  toParty : Person
  newName : Person
  written : Bool
  sent : Moment
  arrived : Moment
  title : Evidence

structure Reciprocal where
  key : Key
  deal : Deal
  obligor : Person
  owner : Person
  currency : Key
  amount : Nat
  basis : Moment
  arises : Moment
  term : Term
  noBar : Evidence
  retained : Evidence

structure Papers where
  debt : Key
  security : Key
  lender : Person
  respondent : Person
  filed : Moment
  route : Obligations.Surety.FilingRoute
  amount : Nat

structure Events where
  principal : Debt
  security : Security
  sale : Assignment
  cash : Item Delivery
  other : Reciprocal
  letter : Item Statement
  court : Papers
  closing : Windup.Entry
  noSuccessor : Evidence
  observed : Moment

namespace Events
def initial (f : Events) : Right :=
  let d := f.principal
  ⟨⟨d.key,d.deal,1,.agreement,d.debtor,d.lender,.doAct,.money d.currency,d.amount⟩,
    .ordinary,⟨d.due,none,some f.security.key⟩⟩
def move (f : Events) : Move :=
  let d := f.principal
  ⟨1,d.deal,d.key,d.debtor,d.lender,f.sale.buyer,f.sale.date⟩
def conveyance (f : Events) : Cession.Event :=
  ⟨f.move,.agreement ⟨f.principal.lender,f.sale.buyer,true,true,f.principal.amount⟩,some f.sale.date⟩
def extra (f : Events) : Bundle.Satellite :=
  {term:={key:=f.security.key},deal:=f.principal.deal,primaryKey:=f.principal.key,
   holder:=f.principal.lender,kind:=.guaranty,since:=f.security.opens,amount:=some f.security.limit}
def notice (f : Events) : Mail.Letter :=
  let s := f.sale
  ⟨f.move,s.sender,s.toParty,s.newName,true,s.written,s.sent,some s.arrived⟩
def certificate (f : Events) : Mail.Paper :=
  ⟨f.move,f.sale.toParty,f.principal.lender,.contract,f.sale.title == .yes,f.sale.arrived⟩
def box (f : Events) : Mail.Box := ⟨.writing,[f.notice],[f.certificate]⟩
def right (f : Events) := Cession.splitAt f.initial f.move f.principal.amount
def balance (f : Events) : Mail.State :=
  ⟨f.principal.lender,f.right.acquired,[f.move],0,0,0⟩
def answerTo (f : Events) : Personal.End.Demand :=
  let p := f.court
  ⟨p.debt,p.security,p.lender,p.respondent,p.filed,p.route,0,p.amount⟩





inductive Kind where
  | transfer | notice | payment | dispatch | receive | demand | termination
  deriving DecidableEq, Repr

def pair (p q : Item Kind) :=
  if p.time.earlier q.time then [p,q] else [q,p]

def history (f : Events) : List (Item Kind) :=
  let d := f.principal.deal
  let items := pair ⟨2,d,f.sale.arrived,.notice⟩ ⟨f.cash.uid,f.cash.deal,f.cash.time,.payment⟩
  let service := match f.letter.what.received with | none => [] | some t => [⟨3,d,t,.receive⟩]
  let endPair := pair ⟨4,d,f.court.filed,.demand⟩ ⟨f.closing.id,d,f.closing.when,.termination⟩
  [⟨1,d,f.sale.date,.transfer⟩] ++ items ++ [⟨f.letter.uid,f.letter.deal,f.letter.time,.dispatch⟩]
    ++ service ++ endPair

def orderProof (f : Events) : Cut.Proof :=
  ⟨f.other.basis,f.other.arises,f.other.term,false,true⟩

def validDates (f : Events) :=
  Trace.ordered f.history && f.security.opens.through f.sale.date &&
  f.sale.arrived.earlier f.letter.time && f.cash.time.earlier f.letter.time &&
  f.sale.date.earlier f.cash.time && f.cash.time != f.sale.arrived &&
  f.sale.date.earlier f.sale.arrived &&
  f.closing.when.through f.security.expires && f.principal.due.earlier f.cash.time &&
  f.principal.due.earlier f.sale.arrived &&
  f.sale.date.through f.sale.sent && f.sale.sent.through f.sale.arrived &&
  f.closing.when.through f.closing.known && f.closing.known.through f.observed &&
  f.court.filed.through f.observed && Cut.ordered f.orderProof &&
  f.other.arises.through f.letter.time

def Calendar (f : Events) :=
  Trace.Admissible f.history ∧ f.security.opens.through f.sale.date=true ∧
  f.sale.arrived.earlier f.letter.time=true ∧ f.cash.time.earlier f.letter.time=true ∧
  f.sale.date.earlier f.cash.time=true ∧ f.cash.time≠f.sale.arrived ∧
  f.sale.date.earlier f.sale.arrived=true ∧
  f.closing.when.through f.security.expires=true ∧ f.principal.due.earlier f.cash.time=true ∧
  f.principal.due.earlier f.sale.arrived=true ∧
  f.sale.date.through f.sale.sent=true ∧ f.sale.sent.through f.sale.arrived=true ∧
  f.closing.when.through f.closing.known=true ∧ f.closing.known.through f.observed=true ∧
  f.court.filed.through f.observed=true ∧
  f.other.basis.through f.other.arises=true ∧
  (∀ k, f.other.term=.on k → f.other.arises.through k=true) ∧
  f.other.arises.through f.letter.time=true

theorem calendar (f : Events) : f.validDates=true ↔ Calendar f := by
  simp only [validDates,Calendar,Bool.and_eq_true,Trace.ordered_iff,Cut.ordered_iff,orderProof,bne_iff_ne,and_assoc]

theorem oneEvent (f : Events) (h : f.validDates=true) (x y : Item Kind)
    (a : x ∈ f.history) (b : y ∈ f.history) (i : x.uid=y.uid) : x=y :=
  Trace.unique_id ((calendar _).mp h).1 a b i

def distinct (f : Events) :=
  Many.distinct [f.principal.debtor,f.principal.lender,f.sale.buyer,f.security.provider] &&
  Many.distinct [f.principal.key,f.other.key,f.security.key]

def positive (f : Events) :=
  decide (0 < f.security.limit ∧ f.security.limit ≤ f.principal.amount ∧
    0 < f.other.amount ∧ 0 < f.cash.what.units ∧ 0 < f.letter.what.amount ∧ 0 < f.court.amount)

def ordinary (f : Events) :=
  f.closing.entity == f.principal.debtor && f.closing.kind == .liquidation &&
    Mail.related .writing f.move f.notice

def Domain (f : Events) :=
  Many.Distinct [f.principal.debtor,f.principal.lender,f.sale.buyer,f.security.provider] ∧
  Many.Distinct [f.principal.key,f.other.key,f.security.key] ∧
  0 < f.security.limit ∧ f.security.limit ≤ f.principal.amount ∧
  0 < f.other.amount ∧ 0 < f.cash.what.units ∧ 0 < f.letter.what.amount ∧ 0 < f.court.amount ∧
  f.closing.entity=f.principal.debtor ∧ f.closing.kind=.liquidation ∧
  Mail.Concerns .writing f.move f.notice

theorem domain (f : Events) :
    (f.distinct && f.positive && f.ordinary)=true ↔ Domain f := by
  simp only [distinct,positive,ordinary,Domain,Bool.and_eq_true,Many.distinct_iff,decide_eq_true_eq,
    beq_iff_eq,Mail.related_iff,and_assoc]

inductive Gate where
  | inconsistent | outside | wrongOrder | incomplete | ready
  deriving DecidableEq, Repr

def conditions (f : Events) := [f.sale.title,f.closing.proof,f.noSuccessor]
def baseGate (f : Events) : Gate :=
  if f.other.noBar = .conflict ∨ Evidence.conflict ∈ f.conditions then .inconsistent
  else if !f.validDates then .wrongOrder
  else if !(f.distinct && f.positive && f.ordinary) || decide (Evidence.no ∈ f.conditions) then .outside
  else if Evidence.unknown ∈ f.conditions then .incomplete else .ready

def Core (f : Events) :=
  Calendar f ∧ Domain f ∧ f.sale.title=.yes ∧ f.closing.proof=.yes ∧
  f.noSuccessor=.yes ∧ f.other.noBar≠.conflict

theorem basic (f : Events) : f.baseGate=.ready ↔ Core f := by
  simp only [Core,←domain,←calendar,baseGate,conditions]
  have n : ∀ x : Evidence, x≠.conflict → x≠.no → x≠.unknown → x=.yes := by
    intro x; cases x <;> simp
  simp only [List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq,
     Bool.or_false,beq_iff_eq]
  constructor
  · intro g
    split at g
    · cases g
    next a =>
      split at g
      · cases g
      next b =>
        split at g
        · cases g
        next c =>
          split at g
          · cases g
          next d =>
            simp only [not_or,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Bool.not_eq_false,decide_eq_true_eq] at a b c d
            exact ⟨b,c.1,n _ (Ne.symm a.2.1) (Ne.symm c.2.1) (Ne.symm d.1),
              n _ (Ne.symm a.2.2.1) (Ne.symm c.2.2.1) (Ne.symm d.2.1),n _ (Ne.symm a.2.2.2) (Ne.symm c.2.2.2)
              (Ne.symm d.2.2),a.1⟩
  · rintro ⟨a,b,c,d,e,g⟩
    simp [a,b,c,d,e,g]

def principalParties (f : Events) :=
  f.cash.what.giver == f.principal.debtor && f.other.owner == f.principal.debtor &&
    (f.other.obligor == f.principal.lender || f.other.obligor == f.sale.buyer)

def gate (f : Events) : Gate :=
  if f.other.retained=.conflict ∨ f.baseGate=.inconsistent then .inconsistent
  else if !f.principalParties || f.other.retained == .no then .outside
  else if f.other.retained=.unknown then .incomplete else f.baseGate

def Admissible (f : Events) :=
  Calendar f ∧ Domain f ∧ f.sale.title=.yes ∧ f.closing.proof=.yes ∧
  f.noSuccessor=.yes ∧ f.other.noBar≠.conflict ∧
  f.other.retained=.yes ∧ f.cash.what.giver=f.principal.debtor ∧
  f.other.owner=f.principal.debtor ∧
  (f.other.obligor=f.principal.lender ∨ f.other.obligor=f.sale.buyer)

theorem supported (f : Events) : f.gate=.ready ↔ Admissible f := by
  have e : f.gate=.ready ↔ f.baseGate=.ready ∧ f.other.retained=.yes ∧
      f.principalParties=true := by
    cases w : f.other.retained <;> cases g : f.baseGate <;> cases r : f.principalParties <;>
      simp [gate,w,g,r]
  rw [e,basic]
  simp only [Admissible,Core,principalParties,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
end Events
end Dogma.Joined
