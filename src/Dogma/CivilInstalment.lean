import Dogma.CivilActionReadings
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment
open Timing Timing.Civil




def pick {α : Type} (p : α → Bool) : List α → Nat → Option α
  | [],_ => none
  | x::xs,n =>
    if p x then
      match n with
      | 0 => some x
      | k+1 => pick p xs k
    else pick p xs n

theorem pick_iff {α : Type} (p : α → Bool) (xs n e) :
    pick p xs n = some e ↔
    ∃ us vs, xs = us ++ e::vs ∧ p e = true ∧ (us.filter p).length = n := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_|⟨x,xs⟩,_,h,_⟩ <;> cases h
  | cons x xs ih =>
    constructor
    · rw [pick]
      split
      · rename_i yes
        cases n with
        | zero =>
          intro h; cases h
          exact ⟨[],xs,rfl,yes,rfl⟩
        | succ k =>
          intro h
          obtain ⟨us,vs,rfl,q,u⟩ := (ih k).mp h
          exact ⟨x::us,vs,rfl,q,by simp [yes,u]⟩
      · rename_i no
        intro h
        obtain ⟨us,vs,rfl,q,u⟩ := (ih n).mp h
        exact ⟨x::us,vs,rfl,q,by simp [List.filter,no,u]⟩
    · rintro ⟨us,vs,a,q,rfl⟩
      cases us with
      | nil => cases a; simp [pick,q]
      | cons y ys =>
        obtain ⟨e,t⟩ := List.cons.inj a
        subst y
        have z := (ih (ys.filter p).length).mpr ⟨ys,vs,t,q,rfl⟩
        cases u : p x <;> simp [pick,List.filter,u,z]

theorem firstHit {α : Type} (p : α → Bool) (xs) : pick p xs 0 = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases k : p x <;> simp [pick,List.find?_cons,k,ih]

def Entry (a : Agreement) (t : Moment) (n : Nat) (e : Item Delivery) :=
  ∃ us vs, tape (journal a) t = us ++ e::vs ∧
    Qualifies a.relation.advance.claim e ∧ e.time.through t = true ∧
    e.what.units = a.threshold ∧ (us.filter (hit a t .exactOne)).length = n

def event (a t n) := pick (hit a t .exactOne) (tape (journal a) t) n

theorem event_iff (a t n e) : event a t n = some e ↔ Entry a t n e := by
  simp only [event,pick_iff,Entry,hit_iff,Agreed,and_assoc]

def date (a : Agreement) (t : Moment) (o : Day) (v : ShortMonth) (n : Nat) :
    Option (Option Outcome) :=
  if safe a t o then
    some ((event a t n).map fun e => ⟨e,finish o v e.time a.count a.unit⟩)
  else none

theorem date_iff (a t o v n e d) :
    date a t o v n = some (some ⟨e,d⟩) ↔
    Ready a t o ∧ Entry a t n e ∧ finish o v e.time a.count a.unit = d := by
  rw [←safe_iff,←event_iff]
  cases k : event a t n <;> cases y : safe a t o <;> simp [date,k,y]
  intro u; rw [u]

theorem waiting (a t o v n) :
    date a t o v n = some none ↔ Ready a t o ∧ ¬ ∃ e, Entry a t n e := by
  simp only [←safe_iff,←event_iff]
  cases k : event a t n <;> cases y : safe a t o <;> simp [date,k,y]

theorem invalid (a t o v n) : date a t o v n = none ↔ ¬ Ready a t o := by
  rw [←safe_iff]
  cases y : safe a t o <;> simp [date,y]

theorem hours (a t o v n e r d) :
    date a t o v n = some (some ⟨e,.clock r d⟩) ↔
    Ready a t o ∧ Entry a t n e ∧ a.unit=.hours ∧ e.time.pos<1440 ∧ r.pos<1440 ∧
    Hours.minute r=Hours.minute e.time+60*a.count ∧ d=walk o r.day := by
  rw [date_iff,clock_iff]

theorem original (a t o v) : date a t o v 0 = compute a t o v .exactOne := by
  unfold date compute
  split
  · rename_i h
    have u := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).1
    have r := ((Bool.and_eq_true ..).mp u).2
    simp only [event,first,Trace.initial,firstHit,r,if_true]
  rfl

end Dogma.ExchangeTime.Linked.CivilTerm.Action.Instalment
