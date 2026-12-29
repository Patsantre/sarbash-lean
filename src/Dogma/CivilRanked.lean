import Dogma.CivilInstalmentOrder
import Dogma.CommonReading



set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Ranked
open Timing Timing.Civil Instalment

inductive Size where | exact | minimum
  deriving Repr, DecidableEq
def clause : Size → Clause
  | .exact => .exactOne
  | .minimum => .atLeastOne

abbrev History := List (Item Delivery)

inductive Counted (a : Agreement) (t : Moment) (s : Size) : History → Nat → Prop
  | empty : Counted a t s [] 0
  | yes {x xs n} : Agreed a t (clause s) x → Counted a t s xs n → Counted a t s (x::xs) (n+1)
  | no {x xs n} : ¬Agreed a t (clause s) x → Counted a t s xs n → Counted a t s (x::xs) n

theorem count_iff (a t s xs n) :
    Counted a t s xs n ↔ (xs.filter (hit a t (clause s))).length = n := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | yes q _ ih => simp [(hit_iff ..).mpr q,ih]
    | no q _ ih => simp [List.filter,Bool.eq_false_iff.mpr (mt (hit_iff ..).mp q),ih]
  rintro rfl
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    by_cases c : Agreed a t (clause s) x
    · simpa only [List.filter,(hit_iff ..).mpr c,if_true,List.length_cons] using Counted.yes c ih
    simpa only [List.filter,Bool.eq_false_iff.mpr (mt (hit_iff ..).mp c)] using Counted.no c ih

def Starts (a t s n e) :=
  ∃ xs ys, tape (journal a) t = xs ++ e::ys ∧ Agreed a t (clause s) e ∧ Counted a t s xs n

def event (a t s n) := pick (hit a t (clause s)) (tape (journal a) t) n

theorem event_iff (a t s n e) : event a t s n = some e ↔ Starts a t s n e := by
  simp only [event,pick_iff,Starts,hit_iff,count_iff]

def date (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (s : Size) (n : Nat) :
    Option (Option Outcome) :=
  if safe a t o then
    some ((event a t s n).map fun e => ⟨e,finish o v e.time a.count a.unit⟩)
  else none

theorem date_iff (a t o v s n e d) :
    date a t o v s n = some (some ⟨e,d⟩) ↔
      Ready a t o ∧ Starts a t s n e ∧ finish o v e.time a.count a.unit=d := by
  rw [←safe_iff,←event_iff]
  cases k : event a t s n <;> cases y : safe a t o <;> simp [date,k,y]
  intro u; rw [u]

theorem waiting (a t o v s n) :
    date a t o v s n = some none ↔ Ready a t o ∧ ¬ ∃ e, Starts a t s n e := by
  simp only [←safe_iff,←event_iff]
  cases k : event a t s n <;> cases y : safe a t o <;> simp [date,k,y]

theorem invalid (a t o v s n) :
    date a t o v s n = none ↔ ¬ Ready a t o := by
  rw [←safe_iff]
  cases y : safe a t o <;> simp [date,y]

theorem hours (a t o v n e r d) :
    date a t o v .minimum n = some (some ⟨e,.clock r d⟩) ↔
    Ready a t o ∧
    (∃ xs ys, tape (journal a) t=xs ++ e::ys ∧
       (Qualifies a.relation.advance.claim e ∧ e.time.through t=true ∧ a.threshold≤e.what.units) ∧
       Counted a t .minimum xs n) ∧
    a.unit=.hours ∧ e.time.pos<1440 ∧ r.pos<1440 ∧
    Hours.minute r=Hours.minute e.time+60*a.count ∧ d=walk o r.day := by
  rw [date_iff,clock_iff]
  rfl

theorem interval (a t o v s i e w d) :
    date a t o v s i=some (some ⟨e,.interval w d⟩) ↔
      Ready a t o ∧ Starts a t s i e ∧
        ∃ n, Count v (walk o e.time.day) a.count n a.unit ∧ w.start=e.time.day+1 ∧
          w.last=e.time.day+n ∧ d=walk o w.last := by
  rw [date_iff]
  apply and_congr_right; intro ok
  have ad := (CivilTerm.admissible_iff ..).mpr ok.1
  exact and_congr_right fun _ => interval_iff _ _ _ _ _ _ _ ad.2 (positive _ _ _ ad)

theorem noDay (a t o v s k e i n) :
    date a t o v s k=some (some ⟨e,.absentNumber i n⟩) ↔
      Ready a t o ∧ Starts a t s k e ∧ (a.unit=.years ∨ a.unit=.months) ∧ v=.unresolved ∧
      i=endIndex (walk o e.time.day) a.count a.unit ∧
      n=(walk o e.time.day).number ∧ size i<n := by
  rw [date_iff,missing_iff]

theorem previous (a t o v n) : date a t o v .exact n = Instalment.date a t o v n := rfl

theorem initial (a t o v s) : date a t o v s 0 = compute a t o v (clause s) := by
  unfold date compute
  split
  · rename_i h
    have u := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).1
    have r := ((Bool.and_eq_true ..).mp u).2
    simp only [event,first,Trace.initial,firstHit,r,if_true]
  rfl

def common (a t o v) (ps : List (Size × Nat)) :=
  CommonReading.ask ps (fun p => date a t o v p.1 p.2)

theorem common_iff (a t o v ps z) : common a t o v ps = .one z ↔
    (∃ p, p ∈ ps) ∧ ∀ p ∈ ps, date a t o v p.1 p.2 = some z := CommonReading.one ..
end Dogma.ExchangeTime.Linked.CivilTerm.Action.Ranked
