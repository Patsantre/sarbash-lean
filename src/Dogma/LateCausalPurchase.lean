import Dogma.LatePriorUse
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Delay.Priority
open Injury.Replace (Contract NewDeal Timing)

structure Proof where
  fromDelay : Cause
  why : Need.Why

def atPoint (x : Need.History) (u : Moment) : Proof :=
  ⟨⟨(Need.title x).lost,(Need.title x).portion,u⟩,x.why⟩

def shopping (x : Need.History) (d : NewDeal) (u : Moment) :=
  let b := x.plan.debt
  d.source==b.key && d.contract != b.deal && d.victim==b.creditor &&
  d.seller != d.victim && d.seller != b.debtor && d.currency==x.money &&
  decide (0<d.qty) && d.qty==b.units && d.replaces==.yes && d.comparable==.yes &&
  d.agreed.through d.known && d.known.through x.found &&
  d.oldDeal==b.deal && d.before==b.object && Injury.Replace.alike d.before d.product &&
  u.through d.agreed && allLive x.plan ⟨0,b.units⟩ d.agreed

def proof (x : Need.History) (u : Moment) :=
  match x.why with
  | .date n e => e.purpose==n && e.title==x.plan.debt && e.showFor==x.plan.debt.creditor
  | .agreement d => shopping x d u
  | .receipt d k a => shopping x d u && k != x.plan.debt.key &&
      d.agreed.earlier a.time && (Need.replacement d k).direct a && a.what.units==d.qty

def attested (x : Need.History) (a : Proof) :=
  x.why==a.why && proof x a.fromDelay.atTime

def read (x : Need.History) (a : Proof) (t : Moment) :=
  if !(x.found.through t) then Evidence.unknown
  else if attested x a then reason x.plan (Need.title x) a.fromDelay t
  else .no

def refused (x : Need.History) (a : Proof) (t : Moment) :=
  attested x a && exercise x.plan (Need.title x) a.fromDelay t
def openRight (x : Need.History) (a : Proof) (t : Moment) :=
  attested x a && available x.plan (Need.title x) a.fromDelay t
def result (x : Need.History) (a : Proof) (t : Moment) :=
  if attested x a then afterNotice x.plan (Need.title x) a.fromDelay t else x.plan

theorem controls (x a t) :
    read x a t=.yes ↔ x.why=a.why ∧ proof x a.fromDelay.atTime=true ∧
      Ground x.plan (Need.title x) a.fromDelay ∧ x.found.through t=true ∧ x.connection=.yes := by
  cases h : x.found.through t <;> cases k : attested x a <;>
    simp only [read,h,k] <;> simp [attested,reason,Need.title,h] at k ⊢ <;>
    simp_all [←applicable,attested,and_assoc]
  split <;> simp_all

theorem action (x a t) :
    refused x a t=true ↔ read x a t=.yes ∧
      ∃ r, x.letter=some r ∧ (Need.whenLost x.why).through r.received=true ∧
        reject .exclusion x.plan (Need.title x).portion a.fromDelay.atTime t r=true := by
  simp only [refused,Bool.and_eq_true,cited,controls,acquired,attested,beq_iff_eq]
  simp only [Need.title,and_assoc,and_left_comm,and_comm]

theorem handed (x a t d k u) (w : x.why=.receipt d k u) (ok : read x a t=.yes) :
    shopping x d a.fromDelay.atTime=true ∧ k≠x.plan.debt.key ∧ d.agreed.earlier u.time=true ∧
    Qualifies (Need.replacement d k) u ∧ u.what.units=d.qty ∧
    a.fromDelay.atTime.through d.agreed=true ∧ u.time.through x.found=true ∧
    x.found.through t=true := by
  obtain ⟨_,p,⟨_,_,_,_,_,j,_⟩,f,_⟩ := (controls ..).mp ok
  simp only [proof,w,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,direct_iff,and_assoc] at p
  have when := p.1
  simp only [shopping,Bool.and_eq_true] at when
  simp [Need.title,w,Need.whenLost] at j
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,when.1.2,j,f⟩

def sameDeal (x : Need.History) (a : Proof) (c : Contract) (d : NewDeal) (t : Moment) :=
  x.plan.debt==c.duty && x.money==c.currency && Need.named x.why==some d &&
  refused x a t && x.letter.any (fun r => c.stopped==r.received) &&
  c.incident==some a.fromDelay.atTime && a.fromDelay.atTime.through d.agreed

def recover (x : Need.History) (a : Proof) (c : Contract) (d : NewDeal) (t : Moment) (m : Timing) :=
  if sameDeal x a c d t then Injury.Replace.run (Need.request m) c t t (.agreed d) [] none else []

theorem cost (x a c d t m z) :
    z∈recover x a c d t m ↔
    x.plan.debt=c.duty ∧ x.money=c.currency ∧ Need.named x.why=some d ∧
    refused x a t=true ∧ (∃ r, x.letter=some r ∧ c.stopped=r.received) ∧
    c.incident=some a.fromDelay.atTime ∧ a.fromDelay.atTime.through d.agreed=true ∧
    Injury.Replace.justified (Need.request m) c t t (.agreed d) [] none z := by
  have cond : z∈recover x a c d t m ↔ sameDeal x a c d t=true ∧
      Injury.Replace.justified (Need.request m) c t t (.agreed d) [] none z := by
    cases h : sameDeal x a c d t <;> simp [recover,h,Injury.Replace.run_iff]
  rw [cond]
  cases h : x.letter <;> simp [sameDeal,h,Option.any,and_assoc]
end Dogma.Redress.Delay.Priority
