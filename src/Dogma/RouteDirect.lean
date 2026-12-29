import Dogma.RoutingLoss


set_option autoImplicit false
namespace Dogma.RoutingLoss.DirectPlus
open Recipient Redress
open Redress.WrongPay (Story)
open Verification Verification.Request

def clear (o : Origin) (s : Story) (t : Moment) :=
  s.later.all fun y => !y.time.through t ||
    (if s.receiver.bond.direct y then o y==some y && y != s.payment
     else !sentOut s.receiver (fromHolder s.payment y) y t || (o y).isSome)

def Separate (o : Origin) (s : Story) (t : Moment) :=
  ∀ y∈s.later, y.time.through t=true →
    (Qualifies s.receiver.bond y → o y=some y ∧ y≠s.payment) ∧
    (Spent s.receiver (fromHolder s.payment y) y t → (o y).isSome=true)

theorem clear_iff (o s t) : clear o s t=true ↔ Separate o s t := by
  unfold clear Separate
  rw [List.all_eq_true]
  have one (y : Pay) :
      (!y.time.through t || (if s.receiver.bond.direct y then o y==some y && y != s.payment
       else !sentOut s.receiver (fromHolder s.payment y) y t || (o y).isSome))=true ↔
      (y.time.through t=true →
      (Qualifies s.receiver.bond y → o y=some y ∧ y≠s.payment) ∧
      (Spent s.receiver (fromHolder s.payment y) y t → (o y).isSome=true)) := by
    cases q : y.time.through t <;> cases p : s.receiver.bond.direct y <;>
      cases k : sentOut s.receiver (fromHolder s.payment y) y t <;>
      cases r : o y <;>
      simp [←direct_iff,←sent_iff,q,p,k,r]
  simp only [one]

theorem distinct {o s t} (ok : Separate o s t) {y} (m : y∈s.later)
    (atCut : y.time.through t=true) (h : Qualifies s.receiver.bond y) :
    ¬ Leg o s.receiver s.payment t y := by
  obtain ⟨g,e⟩ := (ok y m atCut).1 h
  intro a
  exact e (Option.some.inj (g.symm.trans a.1))

theorem past {o s t m} (ok : Separate o s t) (mt : m.through t=true) : Separate o s m := by
  intro y p h
  have ht : y.time.through t=true := by simp only [Moment.through_iff] at mt h ⊢; omega
  exact ⟨(ok y p ht).1,fun g => (ok y p ht).2 ⟨ht,g.2⟩⟩

def ledger (o : Origin) (v : Reading) (s : Story) (t : Moment) :=
  if clear o s t then
    (RoutingLoss.ledger o v s t).map fun a =>
      settle s.receiver.bond.units (a.credited+a.extra+volume s.receiver.bond t s.later)
  else none

def Record (o : Origin) (v : Reading) (s : Story) (t : Moment) (a : Account) :=
  Separate o s t ∧ ∃ b n, RoutingLoss.Record o v s t b ∧ Received s.receiver.bond t s.later n ∧
    Balances s.receiver.bond.units (b.credited+b.extra+n) a

theorem ledger_iff (o v s t a) : ledger o v s t=some a ↔ Record o v s t a := by
  cases h : clear o s t
  · simp [ledger,Record,←clear_iff,h]
  · simp only [ledger,h,if_true,Option.map_eq_some',RoutingLoss.ledger_iff,
      Record,←clear_iff,true_and,←received_iff,settle_iff]
    constructor
    · rintro ⟨b,g,w⟩
      exact ⟨b,_,g,rfl,w⟩
    · rintro ⟨b,n,g,rfl,w⟩
      exact ⟨b,g,w⟩

theorem count (o v s t a) (h : Record o v s t a) :
    Balances s.receiver.bond.units
      (amount v s t (arrivals o s t)+volume s.receiver.bond t s.later) a := by
  obtain ⟨_,b,n,k,p,r⟩ := h
  have j : b.credited + b.extra=amount v s t (arrivals o s t) :=
    ((settle_iff ..).mp (visibleAmount _ _ _ _ _ k).symm).2.1
  rwa [j,←(received_iff ..).mpr p] at r

theorem prior (o v s m t a) (mt : m.through t=true) (h : Record o v s t a) :
    ∃ b, Record o v s m b ∧ a.openAmount ≤ b.openAmount := by
  obtain ⟨d,c,n,k,p,r⟩ := h
  obtain ⟨g,l,x⟩ := RoutingLoss.prior o v s m t c mt k
  have f := cut_monotone s.receiver.bond s.later m t mt
  have now := (totals _ _ _ _ _ k).1
  have old := (totals _ _ _ _ _ l).1
  have sum := (received_iff ..).mpr p
  refine ⟨_,⟨past d mt,g,_,l,(received_iff ..).mp rfl,(settle_iff ..).mp rfl⟩,?_⟩
  have upper := (totals _ _ _ _ _ l).2.2.1
  obtain ⟨i,j,k1⟩ := r
  simp only [settle]
  rcases k1 with y|y <;> rcases upper with w|w <;> omega

end Dogma.RoutingLoss.DirectPlus
