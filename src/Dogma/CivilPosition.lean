import Dogma.CivilRanked



set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal
open Timing Timing.Civil
open Ranked (History Size clause)
open Instalment (pick pick_iff)

def direct (a : Agreement) (t : Moment) (e : Item Delivery) :=
  a.relation.advance.claim.direct e && e.time.through t

def Paid (a : Agreement) (t : Moment) (e : Item Delivery) :=
  Qualifies a.relation.advance.claim e ∧ e.time.through t=true

theorem direct_iff (a t e) : direct a t e=true ↔ Paid a t e := by
  simp only [direct,Paid,Bool.and_eq_true,Dogma.direct_iff]

def SizeFits (a : Agreement) (s : Size) (e : Item Delivery) :=
  match s with
  | .exact => e.what.units=a.threshold
  | .minimum => a.threshold≤e.what.units

theorem both (a t s e) :
    Agreed a t (clause s) e ↔ Paid a t e ∧ SizeFits a s e := by
  cases s <;> simp [Agreed,clause,Paid,SizeFits,and_assoc]

def atIndex (a t n) := pick (direct a t) (tape (journal a) t) n

def Slot (a t n e) :=
  ∃ xs ys, tape (journal a) t=xs ++ e::ys ∧ Paid a t e ∧
    (xs.filter (direct a t)).length = n

theorem at_iff (a t n e) : atIndex a t n=some e ↔ Slot a t n e := by
  simp only [atIndex,pick_iff,direct_iff,Slot]

inductive ResultOf where
  | waiting
  | failed (e : Item Delivery)
  | calculated (z : Outcome)
  deriving Repr, DecidableEq

def inspect (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (s : Size) (n : Nat) :=
  if safe a t o then
    some (match atIndex a t n with
    | none => ResultOf.waiting
    | some e => if hit a t (clause s) e then
        .calculated ⟨e,finish o v e.time a.count a.unit⟩ else .failed e)
  else none

theorem invalid (a t o v s n) :
    inspect a t o v s n=none ↔ ¬ Ready a t o := by simp [inspect,safe_iff]

theorem waiting (a t o v s n) :
    inspect a t o v s n=some .waiting ↔ Ready a t o ∧ ¬∃ e, Slot a t n e := by
  simp only [inspect,←at_iff,←safe_iff]
  cases atIndex a t n with
  | none => simp
  | some z => cases k' : hit a t (clause s) z <;> simp [k']

theorem failed (a t o v s n e) :
    inspect a t o v s n=some (.failed e) ↔
    Ready a t o ∧ Slot a t n e ∧ ¬SizeFits a s e := by
  have d : ∀ z, atIndex a t n=some z → Paid a t z := by
    intro z g
    obtain ⟨_,_,_,m,_⟩ := (at_iff ..).mp g
    exact m
  simp only [inspect,←at_iff,←safe_iff]
  cases k : atIndex a t n with
  | none => simp
  | some z =>
    have m := d z k
    have eq : hit a t (clause s) z = true ↔ SizeFits a s z := by rw [hit_iff,both,and_iff_right m]
    by_cases g : z=e
    · subst z
      cases q : hit a t (clause s) e <;> simp [q,← eq]
    cases q : hit a t (clause s) z <;> simp [g,q]

def Starts (a t s n e) := Slot a t n e ∧ SizeFits a s e

theorem calculated (a t o v s n e r) :
    inspect a t o v s n=some (.calculated ⟨e,r⟩) ↔
    Ready a t o ∧ Starts a t s n e ∧ finish o v e.time a.count a.unit=r := by
  simp only [inspect,Starts,←at_iff,←safe_iff]
  cases k : atIndex a t n with
  | none => simp
  | some z =>
    obtain ⟨_,_,_,p,_⟩ := (at_iff ..).mp k
    have eq : hit a t (clause s) z = true ↔ SizeFits a s z := by rw [hit_iff,both,and_iff_right p]
    by_cases g : z=e
    · subst z
      cases q : hit a t (clause s) e <;> simp [q,← eq]
    cases q : hit a t (clause s) z <;> simp [g,q]

def project : ResultOf → Option Outcome
  | .waiting | .failed _ => none
  | .calculated r => some r

def date (a t o v s n) := (inspect a t o v s n).map project

theorem date_iff (a t o v s n e r) :
    date a t o v s n=some (some ⟨e,r⟩) ↔
    Ready a t o ∧ Starts a t s n e ∧ finish o v e.time a.count a.unit=r := by
  rw [←calculated,date]
  cases inspect a t o v s n with
  | none => simp
  | some u => cases u <;> simp [project]

theorem hours (a t o v s n e r d) :
    date a t o v s n=some (some ⟨e,.clock r d⟩) ↔
    Ready a t o ∧ Starts a t s n e ∧
    a.unit=.hours ∧ e.time.pos<1440 ∧ r.pos<1440 ∧
    Hours.minute r=Hours.minute e.time+60*a.count ∧ d=walk o r.day := by
  rw [date_iff,clock_iff]

theorem interval (a t o v s n e w d) :
    date a t o v s n=some (some ⟨e,.interval w d⟩) ↔
      Ready a t o ∧ Starts a t s n e ∧
        ∃ i, Count v (walk o e.time.day) a.count i a.unit ∧ w.start=e.time.day+1 ∧
          w.last=e.time.day+i ∧ d=walk o w.last := by
  rw [date_iff]
  apply and_congr_right; intro ok
  have ad := (CivilTerm.admissible_iff ..).mpr ok.1
  exact and_congr_right fun _ => interval_iff _ _ _ _ _ _ _ ad.2 (positive _ _ _ ad)

theorem noDay (a t o v s n e i j) :
    date a t o v s n=some (some ⟨e,.absentNumber i j⟩) ↔
      Ready a t o ∧ Starts a t s n e ∧ (a.unit=.years ∨ a.unit=.months) ∧ v=.unresolved ∧
      i=endIndex (walk o e.time.day) a.count a.unit ∧
      j=(walk o e.time.day).number ∧ size i<j := by
  rw [date_iff,missing_iff]

end Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal
