import Dogma.CoverRefusal
import Dogma.Gain



set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending
open Exchange.Batch (Entries seen)

structure Review where
  event : Key
  receipt : Key
  who : Person
  fromWhom : Person
  held : Nat
  atExpense : Bool
  deriving Repr,DecidableEq

structure Request where
  a : Act
  initial : Item Delivery
  record : Option (Item Review)
  deriving Repr,DecidableEq

def identifiable (x : Request) (ys : Entries) (t : Moment) :=
  let s := x.a.c.facts
  let y := x.initial
  s.payback==y.uid && ((seen ys t).filter (s.o.cash.direct ·))==[y] &&
    s.o.cash.direct y && y.what.units==s.o.cash.units &&
    y.deal==s.o.lot.deal && y.what.giver==s.o.lot.creditor &&
    y.what.recipient==s.o.lot.debtor && y.what.object==.money s.currency

def before (x : Request) (ys : Entries) (t : Moment) :=
  let s := x.a.c.facts
  x.a.notice.any fun r => x.initial.time.earlier r.time &&
    (seen ys t).all fun e => !(refund s).direct e || r.time.earlier e.time

def located (x : Request) (ys : Entries) (t : Moment) (p : Item Review) :=
  let y := x.initial
  p.deal==y.deal && p.what.receipt==y.uid && p.what.fromWhom==y.what.giver &&
  p.what.who==y.what.recipient && decide (p.what.held≤y.what.units) &&
  (x.a.notice.any fun r => p.what.event==r.uid && p.uid != r.uid && r.time.earlier p.time) &&
  (seen ys t).all fun e => p.uid != e.uid && p.time != e.time

def amount (x : Request) (p : Item Review) : Item Gain.Transfer :=
  let y := x.initial
  ⟨y.uid,y.deal,y.time,⟨y.what.giver,y.what.recipient,x.a.c.facts.currency,y.what.units,
     p.what.held,p.what.atExpense⟩⟩

inductive Finding where
  | outside | noNotice | conflicting | unverified | notShown
  | due (b : Bond) (left : Account)
  deriving Repr,DecidableEq

def payable (s : Study) (b : Bond) (ys : Entries) (t : Moment) :=
  balance b s.reckoning (seen ys t)

def refundCase (x : Request) (ys : Entries) (t : Moment) :=
  let s := x.a.c.facts
  if !(verified s t ys && identifiable x ys t && proper x.a ys t) then Finding.outside else
  if !decision x.a ys t then .noNotice else
  if !before x ys t then .conflicting else
  match x.record with
  | none => .unverified
  | some p =>
    if !p.time.through t then .unverified else
    if !located x ys t p then .conflicting else
    match Gain.recover (amount x p) with
    | none => .notShown
    | some b => .due b (payable s b ys t)

def Title (x : Request) (ys : Entries) (t : Moment) (b : Bond) :=
  Full x.a.c.facts t ys ∧ identifiable x ys t=true ∧ proper x.a ys t=true ∧
  (∃ r, Effective x.a ys t r) ∧ before x ys t=true ∧
  ∃ p, x.record=some p ∧ p.time.through t=true ∧ located x ys t p=true ∧
       Gain.Unjust (amount x p) b

theorem justified (x ys t b m) : refundCase x ys t=.due b m ↔
    Title x ys t b ∧ payable x.a.c.facts b ys t=m := by
  simp only [Title,←full,←given,←Gain.recover_iff]
  cases e : x.record with
  | none =>
    simp [refundCase,e]
    repeat' first | split | simp
  | some p =>
    cases h : Gain.recover (amount x p) with
    | none =>
      simp [refundCase,e,h]
      repeat' first | split | simp
    | some y =>
      simp only [refundCase,e,h,Option.some.injEq,exists_eq_left,Finding.due.injEq]
      repeat' first | split | simp_all [and_assoc]
      intro a u i
      simp_all

theorem linked (x ys t b) (p : Title x ys t b) :
    b.key=x.a.c.facts.payback ∧ b.source=x.initial.uid ∧ b.deal=x.a.c.facts.o.lot.deal ∧
    b.debtor=x.a.c.facts.o.lot.debtor ∧ b.creditor=x.a.c.facts.o.lot.creditor ∧
    b.object=.money x.a.c.facts.currency ∧ b.conduct=.doAct ∧
    ∃ y,x.record=some y ∧ 0<b.units ∧ y.what.held+b.units=x.a.c.facts.o.cash.units := by
  obtain ⟨_,i,_,_,_,y,q,_,_,_,_,n,w,k,rfl⟩ := p
  simp only [identifiable,Bool.and_eq_true,beq_iff_eq,and_assoc] at i
  obtain ⟨e,_,_,j,d,c,h,_⟩ := i
  exact ⟨e.symm,rfl,d,h,c,rfl,rfl,y,q,w,k.trans j⟩

theorem endAndDebt (x ys t b m) (p : refundCase x ys t=.due b m) :
    (∀ i a v z,(z,true)∉path i x.a ys t a v) ∧
    ∃ r,Effective x.a ys t r ∧
      ∀ n, n<x.a.c.facts.o.lot.units → Delay.openAt (residual x.a ys t) n r.time=false := by
  obtain ⟨⟨_,_,_,⟨r,h⟩,_⟩,_⟩ := (justified ..).mp p
  refine ⟨fun i a v z => cannot i _ _ _ a v z ((given ..).mpr ⟨r,h⟩),r,h,?_⟩
  intro n k
  rw [←Bool.not_eq_true,ends x.a ys t r h n k]
  simp [Moment.before_iff]

end Dogma.Redress.Release.Worth.Ending
