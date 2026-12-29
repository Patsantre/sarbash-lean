import Dogma.PricePeriod
import Dogma.SaleText
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Interest.Deferred

inductive Source where | refinancing | lending | other
  deriving Repr, DecidableEq
structure RateSpan where
  kind : Source
  since : Nat
  before : Nat
  value : Nat
  deriving Repr, DecidableEq

def rates (xs : List RateSpan) (d : Nat) :=
  match xs.filter (fun x => x.kind==.refinancing && decide (x.since≤d ∧ d<x.before)) with
  | [r] => some r.value
  | _ => none

theorem chosen (xs d k) : rates xs d=some k ↔ ∃ x,
    xs.filter (fun r => r.kind==.refinancing && decide (r.since≤d ∧ d<r.before))=[x] ∧ x.value=k := by
  unfold rates
  split <;> simp_all

structure Project where
  draft : Key
  terms : Sale.Terms
  dueDay : Nat
  onCredit : Term
  percentage : Rate
  deriving Repr, DecidableEq
structure Story where
  project : Project
  archive : List Project
  approvals : Origin.Assembly
  seller : Activity
  buyer : Activity
  statute : Term
  delivery : Item Delivery
  payments : List (Item Delivery)
  cut : Moment
  table : List RateSpan

def saleFile (s : Story) : Sale.DealFile :=
  ⟨s.project.terms,s.approvals,s.delivery::s.payments,s.cut⟩
def source (s : Story) : List Sale.Signed.Draft :=
  s.archive.map fun p => ⟨p.draft,p.terms⟩
def obligation (s : Story) : Relation :=
  ⟨Sale.fee s.project.terms,s.buyer,s.seller,.price,s.statute,s.project.onCredit⟩
def file (s : Story) : File :=
  ⟨obligation s,⟨0,0,s.project.terms.price,0,0,0⟩,none,none,s.payments⟩

def formed (s : Story) :=
  s.approvals.draft==s.project.draft &&
  (s.archive.filter fun a => a.draft==s.project.draft)==[s.project] &&
  s.approvals.rest.isEmpty && Many.distinct (s.approvals.votes.map Origin.Consent.actor) &&
  s.approvals.votes.all (fun a => decide (a.actor ∈ s.approvals.people)) &&
  (Sale.Signed.read (source s) (saleFile s)).isSome

def credit (s : Story) :=
  formed s && decide (s.delivery.time.day<s.project.dueDay) &&
  s.delivery.time.through s.cut &&
  PricePeriod.ready (file s) (Sale.transfer s.project.terms) s.delivery &&
  s.payments.all fun p => (obligation s).bond.direct p && p.time.through s.cut

theorem proper (s) : credit s=true ↔ formed s=true ∧
    s.delivery.time.day<s.project.dueDay ∧ s.delivery.time.through s.cut=true ∧
    PricePeriod.Exchange (file s) (Sale.transfer s.project.terms) s.delivery ∧
    ∀ p ∈ s.payments, Qualifies (obligation s).bond p ∧ p.time.through s.cut=true := by
  simp [credit,List.all_eq_true,PricePeriod.connection,direct_iff,and_assoc]

theorem twoDebts {s} (ok : credit s=true) :
    (s.archive.filter fun a => a.draft==s.approvals.draft)=[s.project] ∧
    Sale.Signed.creates s.approvals (source s) s.project.terms Sale.transfer ∧
    Sale.Signed.creates s.approvals (source s) s.project.terms Sale.fee := by
  have h := ((proper ..).mp ok).1
  simp only [formed,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨v,n,_,_,_,k⟩ := h
  have q : (s.archive.filter fun a => a.draft==s.approvals.draft)=[s.project] := by rwa [v]
  cases g : Sale.Signed.read (source s) (saleFile s) with
  | none => simp [g] at k
  | some a => exact ⟨q,Sale.Signed.bothDebts g⟩

inductive Start where | received | overdue
  deriving Repr, DecidableEq

def fromDay (s : Story) (v : Start) (endDay : Nat) :=
  match v with
  | .received => s.delivery.time.day
  | .overdue => min (s.project.dueDay+1) endDay

def lastDay (s : Story) := PricePeriod.finish (file s) s.delivery s.cut.day

def estimate (s : Story) (mode : Scope) (v : Start) : Option (Nat × Nat) := do
  if credit s && liable (title mode (obligation s)) then
    let k ← lastDay s
    let d := fromDay s v k
    let z ← accrue (PricePeriod.principal (file s))
      (rate (rates s.table) s.project.percentage) d (k-d)
    return (k,z)
  else none

theorem calculated (s m v k z) :
    estimate s m v=some (k,z) ↔ credit s=true ∧ Positive m (obligation s) ∧
    lastDay s=some k ∧
    InterestDue (PricePeriod.principal (file s)) (rate (rates s.table) s.project.percentage)
      (fromDay s v k) (k-fromDay s v k) z := by
  simp only [estimate,Bool.and_eq_true,title_iff,←accrue_iff]
  split
  · rename_i h
    simp only [Bool.and_eq_true,title_iff] at h
    simp [h.1,h.2,bind,Option.bind_eq_some,pure]
  · rename_i h
    simp only [Bool.and_eq_true,title_iff] at h
    constructor
    · intro e; cases e
    · intro u; exact (h ⟨u.1,u.2.1⟩).elim

theorem receipt_iff (s m k z) :
    estimate s m .received=some (k,z) ↔ credit s=true ∧ Positive m (obligation s) ∧
    PricePeriod.report (file s) (Sale.transfer s.project.terms) s.delivery s.cut.day
      (rate (rates s.table) s.project.percentage)=.final k z := by
  rw [calculated,PricePeriod.public_iff]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,((proper ..).mp a).2.2.2.1,c,d⟩
  · rintro ⟨a,b,_,c,d⟩
    exact ⟨a,b,c,d⟩

theorem order {s m v k z} (h : estimate s m v=some (k,z)) :
    s.delivery.time.day ≤ k ∧ k ≤ s.cut.day ∧
    ∀ p ∈ s.payments, s.delivery.time.earlier p.time=true ∧
      p.what.giver=s.project.terms.buyer ∧ p.what.recipient=s.project.terms.seller := by
  obtain ⟨a,_,c,_⟩ := (calculated ..).mp h
  obtain ⟨l,u,_⟩ := (PricePeriod.finished ..).mp c
  obtain ⟨_,_,_,w,ps⟩ := (proper ..).mp a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,every⟩ := w
  exact ⟨l,u,fun p hp => let q := (ps p hp).1
    ⟨(every p hp).2 q,q.2.2.1.1.symm,q.2.2.1.2.1.symm⟩⟩

end Dogma.Interest.Deferred
