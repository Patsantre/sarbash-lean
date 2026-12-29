import Dogma.CivilInstalment
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment
open Timing Timing.Civil



inductive Counted (a : Agreement) (t : Moment) : List (Item Delivery) → Nat → Prop
  | empty : Counted a t [] 0
  | paid {x xs n} : Agreed a t .exactOne x → Counted a t xs n → Counted a t (x::xs) (n+1)
  | skip {x xs n} : ¬Agreed a t .exactOne x → Counted a t xs n → Counted a t (x::xs) n

theorem counted_iff (a t xs n) :
    Counted a t xs n ↔ (xs.filter (hit a t .exactOne)).length = n := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | paid q _ ih => simp [(hit_iff ..).mpr q,ih]
    | skip q _ ih => simp [List.filter,Bool.eq_false_iff.mpr (mt (hit_iff ..).mp q),ih]
  rintro rfl
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    by_cases c : Agreed a t .exactOne x
    · simpa only [List.filter,(hit_iff ..).mpr c,if_true,List.length_cons] using
        Counted.paid c ih
    simpa only [List.filter,Bool.eq_false_iff.mpr (mt (hit_iff ..).mp c)] using (Counted.skip c ih)

theorem starts_iff (a t o v n e d) :
    date a t o v n = some (some ⟨e,d⟩) ↔
    Ready a t o ∧
    (∃ xs ys, tape (journal a) t = xs ++ e::ys ∧ Agreed a t .exactOne e ∧ Counted a t xs n) ∧
    finish o v e.time a.count a.unit = d := by
  simp only [date_iff,Entry,counted_iff,Agreed,and_assoc]

theorem interval (a t o v n0 e w d) :
    date a t o v n0=some (some ⟨e,.interval w d⟩) ↔
      Ready a t o ∧ Entry a t n0 e ∧
        ∃ n, Count v (walk o e.time.day) a.count n a.unit ∧ w.start=e.time.day+1 ∧
          w.last=e.time.day+n ∧ d=walk o w.last := by
  rw [date_iff]
  apply and_congr_right; intro ok
  have ad := (CivilTerm.admissible_iff ..).mpr ok.1
  exact and_congr_right fun _ => interval_iff _ _ _ _ _ _ _ ad.2 (positive _ _ _ ad)

theorem noDay (a t o v n0 e i n) :
    date a t o v n0=some (some ⟨e,.absentNumber i n⟩) ↔
    Ready a t o ∧ Entry a t n0 e ∧ (a.unit=.years ∨ a.unit=.months) ∧ v=.unresolved ∧
      i=endIndex (walk o e.time.day) a.count a.unit ∧
      n=(walk o e.time.day).number ∧ size i<n := by
  rw [date_iff,missing_iff]

end Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment
