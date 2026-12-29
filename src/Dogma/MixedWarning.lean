import Dogma.MixedOpportunity
import Dogma.ReplaceValue


set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Prices
open Injury.Replace (NewDeal gap)

structure Warning where
  about : Bond
  author : Person
  customer : Person
  promised : Moment
  sent : Moment
  delivered : Option Moment
  deriving DecidableEq, Repr

structure Offer where
  about : Bond
  seller : Person
  currency : Key
  product : Object
  qty : Nat
  price : Nat
  dated : Moment
  available : Bool
  deriving DecidableEq, Repr

structure Case where
  item : Key
  original : Nat
  born : Moment
  file : Fault.File
  receipt : NewDeal
  warning : Warning
  opportunity : Offer
  days : Nat
  id : Key
  reasonable : Bool
  skippedWithFault : Evidence
  evaluated : Moment
  court : Moment
  deriving DecidableEq, Repr

def last (d : Moment) (n : Nat) := Moment.mk (d.day+n) d.pos

def aware (x : Case) (d : Moment) :=
  let b := x.file.breach.debt
  let w := x.warning
  w.about==b && w.author==b.debtor && w.customer==b.creditor &&
    w.promised==x.file.breach.event && x.born.through w.sent && w.sent.through d && d.earlier w.promised

def timely (x : Case) (d : Moment) :=
  let o := x.opportunity
  let b := x.file.breach.debt
  aware x d && d.earlier o.dated && o.dated.through (last d x.days) &&
    o.about==b && o.seller != b.debtor && o.seller != b.creditor &&
    o.currency==x.receipt.currency && o.product==b.object && o.qty==b.units && o.available

def informed (x : Case) := x.warning.delivered.any (timely x)
def delayed (x : Case) :=
  x.warning.delivered.any fun d => aware x d && (last d x.days).earlier x.receipt.agreed

def gross (x : Case) :=
  gap .buyer (x.receipt.qty*x.original) (x.receipt.qty*x.receipt.each) 0
def earlier (x : Case) :=
  gap .buyer (x.receipt.qty*x.original) (x.receipt.qty*x.opportunity.price) 0
def avoidable (x : Case) := if informed x then gross x-earlier x else 0

def loss (x : Case) : Loss :=
  let b := x.file.breach.debt
  ⟨x.id,b.deal,b.key,b.creditor,b.debtor,x.receipt.agreed,true,x.receipt.currency,gross x⟩
def matter (x : Case) : Opportunity.Matter :=
  ⟨x.file,loss x,x.evaluated,x.court,x.reasonable,delayed x,avoidable x,false,x.skippedWithFault⟩

def sound (x : Case) :=
  let i := x.file.breach
  let b := i.debt
  let d := x.receipt
  b.basis==Ground.agreement && b.object==Object.thing x.item && b.conduct==Mode.doAct &&
  i.kind==Breach.missing && d.source==b.key && d.contract != b.deal && d.oldDeal==b.deal &&
  d.victim==b.creditor && d.seller != b.creditor && d.seller != b.debtor &&
  d.before==b.object && d.product==b.object && d.qty==b.units && decide (0<d.qty) &&
  d.replaces==.yes && d.comparable==.yes && i.event.earlier d.agreed &&
  d.agreed.through d.known && d.known.through x.evaluated && x.born.through i.event && decide (0<x.days)

def Sale (x : Case) :=
  let i := x.file.breach
  let b := i.debt
  let d := x.receipt
  b.basis=.agreement ∧ b.object=.thing x.item ∧ b.conduct=.doAct ∧ i.kind=.missing ∧
  d.source=b.key ∧ d.contract≠b.deal ∧ d.oldDeal=b.deal ∧ d.victim=b.creditor ∧
  d.seller≠b.creditor ∧ d.seller≠b.debtor ∧ d.before=b.object ∧ d.product=b.object ∧
  d.qty=b.units ∧ 0<d.qty ∧ d.replaces=.yes ∧ d.comparable=.yes ∧
  i.event.earlier d.agreed=true ∧ d.agreed.through d.known=true ∧
  d.known.through x.evaluated=true ∧ x.born.through i.event=true ∧ 0<x.days

theorem replacement (x) : sound x=true ↔ Sale x := by simp [sound,Sale,and_assoc]

theorem received (x d) : aware x d=true ↔
    x.warning.about=x.file.breach.debt ∧ x.warning.author=x.file.breach.debt.debtor ∧
    x.warning.customer=x.file.breach.debt.creditor ∧
    x.warning.promised=x.file.breach.event ∧ x.born.through x.warning.sent=true ∧ x.warning.sent.through d=true ∧
    d.earlier x.warning.promised=true := by simp [aware,and_assoc]

theorem missed (x) : informed x=true ∧ delayed x=true ↔
    ∃ d,x.warning.delivered=some d ∧ aware x d=true ∧ d.earlier x.opportunity.dated=true ∧
      x.opportunity.dated.through (last d x.days)=true ∧ (last d x.days).earlier x.receipt.agreed=true ∧
      x.opportunity.about=x.file.breach.debt ∧ x.opportunity.seller≠x.file.breach.debt.debtor ∧
      x.opportunity.seller≠x.file.breach.debt.creditor ∧
      x.opportunity.currency=x.receipt.currency ∧ x.opportunity.product=x.file.breach.debt.object ∧
      x.opportunity.qty=x.file.breach.debt.units ∧ x.opportunity.available=true := by
  cases a : x.warning.delivered <;>
    simp [informed,delayed,timely,a,Option.any,and_assoc,and_left_comm,and_comm]

theorem bound (x) : avoidable x≤gross x := by unfold avoidable;split <;> omega
theorem power (v x k) : Opportunity.choice v (matter x) k=true ↔
    informed x=true ∧ delayed x=true ∧ earlier x<gross x ∧ x.reasonable=true ∧
      (v.omitted=.objective ∨ k=true) := by
  have law (a b : Nat) : 0<a-b ↔ b<a := by omega
  cases q : informed x <;>
    simp [Opportunity.opened,matter,avoidable,q,law,and_assoc,and_left_comm,and_comm]
end Dogma.Redress.Shared.Division.Prices
