import Dogma.CivilPeriod
import Dogma.LinkedDate
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.ExchangeTime.Linked.CivilTerm
open Timing Timing.Civil




structure Agreement where
  relation : Exchange
  complete : Bool
  threshold : Nat
  count : Nat
  unit : UnitOfTime
  deriving Repr, DecidableEq

def journal (a : Agreement) : Contract :=
  ⟨a.relation,a.complete,a.threshold,a.count⟩
def ofDays (c : Contract) : Agreement := ⟨c.x,c.complete,c.startAmount,c.days,.days⟩
def trigger (a : Agreement) (t : Moment) :=
  Advance.threshold (basis (journal a)) t (tape (journal a) t)
def Event (a : Agreement) (t : Moment) :=
  Advance.Trigger (basis (journal a)) t (tape (journal a) t)
def admissible (a : Agreement) (t : Moment) (o : Day) :=
  permitted (journal a) t=true ∧ Valid o

def AnyTerm (a : Agreement) (t : Moment) (o : Day) :=
  a.complete=true ∧ t.through a.relation.advance.cut=true ∧ Connected a.relation ∧
  a.relation.advance.claim.creditor≠a.relation.advance.claim.debtor ∧
  a.relation.advance.claim.source=a.relation.principal.source ∧
  a.relation.advance.claim.basis=.agreement ∧ a.relation.principal.basis=.agreement ∧
  a.relation.advance.claim.conduct=.doAct ∧ a.relation.principal.conduct=.doAct ∧
  0<a.relation.principal.units ∧ 0<a.threshold ∧
  a.threshold≤a.relation.advance.claim.units ∧ 0<a.count ∧
  Trace.Admissible (tape (journal a) t) ∧ Valid o

theorem admissible_iff (a t o) : admissible a t o ↔ AnyTerm a t o := by
  simp only [admissible,Linked.admissible,and_assoc];rfl

theorem positive (a t o) (h : admissible a t o) : 0<a.count := by
  have g := h.1
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at g
  exact g.1.2

structure Outcome where
  act : Item Delivery
  period : Result
  deriving Repr, DecidableEq



def inspect (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) : Option (Option Outcome) :=
  if permitted (journal a) t && usable o then
    some ((trigger a t).map fun e => ⟨e,finish o v e.time a.count a.unit⟩)
  else none

theorem effective (a t o v e r) :
    inspect a t o v=some (some ⟨e,r⟩) ↔
      admissible a t o ∧ Event a t e ∧ finish o v e.time a.count a.unit=r := by
  have eq : trigger a t=some e ↔ Event a t e := Advance.threshold_iff ..
  rw [←eq]
  simp only [inspect]
  split
  · rename_i ok
    change (permitted (journal a) t && usable o)=true at ok
    have valid : admissible a t o := (and_congr_right (fun _ => usable_iff o)).mp (Bool.and_eq_true .. |>.mp ok)
    cases trigger a t <;> simp [valid]
    intro z; rw [z]
  rename_i bad
  simp [usable_iff,admissible] at bad ⊢
  intros
  exact (bad (by assumption) (by assumption)).elim

theorem waiting_iff (a t o v) :
    inspect a t o v=some none ↔ admissible a t o ∧ ¬∃ e, Event a t e := by
  have no : (¬∃ e, Event a t e) ↔ trigger a t=none := by
    simp only [Event,←Advance.threshold_iff,trigger]
    cases Advance.threshold (basis (journal a)) t (tape (journal a) t) <;> simp
  rw [no]
  simp only [inspect]
  split <;> rename_i h <;> simp only [Bool.and_eq_true,usable_iff] at h
  · have good : admissible a t o := h
    simp [good]
  constructor
  · intro e; contradiction
  exact fun g => (h g.1).elim

theorem window_iff (a t o v e w d) :
    inspect a t o v=some (some ⟨e,.interval w d⟩) ↔
      AnyTerm a t o ∧ Event a t e ∧
        ∃ n, Count v (walk o e.time.day) a.count n a.unit ∧ w.start=e.time.day+1 ∧
          w.last=e.time.day+n ∧ d=walk o w.last := by
  rw [effective,←admissible_iff]
  apply and_congr_right; intro ok
  exact and_congr_right fun _ => interval_iff _ _ _ _ _ _ _ ok.2 (positive _ _ _ ok)

theorem hour_exact (a t o v e r d) :
    inspect a t o v=some (some ⟨e,.clock r d⟩) ↔
    AnyTerm a t o ∧ Event a t e ∧ a.unit=.hours ∧ e.time.pos<1440 ∧ r.pos<1440 ∧
      Hours.minute r=Hours.minute e.time+60*a.count ∧ d=walk o r.day := by
  rw [effective,admissible_iff,clock_iff]

theorem missing (a t o v e i n) :
    inspect a t o v=some (some ⟨e,.absentNumber i n⟩) ↔
    AnyTerm a t o ∧ Event a t e ∧ (a.unit=.years ∨ a.unit=.months) ∧ v=.unresolved ∧
      i=endIndex (walk o e.time.day) a.count a.unit ∧
      n=(walk o e.time.day).number ∧ size i<n := by
  rw [effective,admissible_iff,missing_iff]

def daysOnly (r : Outcome) : Option Window :=
  match r.period with | .interval w _ => some w | _ => none

theorem sameDays (c t o v) (good : Valid o) :
    (inspect (ofDays c) t o v).map (fun s => s.bind daysOnly)=scheduled c t := by
  have isUsable : usable o=true := (usable_iff ..).mpr good
  have back : journal (ofDays c)=c := rfl
  cases p : permitted c t with
  | false => simp [inspect,back,p,scheduled]
  | true =>
    have pos : 0<c.days := positive (ofDays c) t o ⟨p,good⟩
    cases h : Advance.threshold (basis c) t (tape c t) <;>
      simp only [inspect,back,p,scheduled,isUsable,trigger,h,Advance.waiting,if_pos pos] <;> rfl

theorem postponed (a t o v e w d closed fuel u) :
    inspect a t o v=some (some ⟨e,.interval w d⟩) ∧
        Advance.nextDate closed w.last fuel=some u ↔
    (AnyTerm a t o ∧ Event a t e ∧ ∃ n, Count v (walk o e.time.day) a.count n a.unit ∧
      w.start=e.time.day+1 ∧ w.last=e.time.day+n ∧ d=walk o w.last) ∧
      w.last≤u ∧ u<w.last+fuel ∧ u∉closed ∧ ∀ k, w.last≤k → k<u → k∈closed := by
  rw [window_iff,Advance.open_iff]
end Dogma.ExchangeTime.Linked.CivilTerm
