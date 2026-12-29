import Dogma.CivilMonths
import Dogma.HourWindow
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Timing.Civil

def length (v : ShortMonth) (x : Day) (n : Nat) : UnitOfTime → Option Nat
  | .years => addMonths v x (12*n)
  | .months => addMonths v x n
  | .weeks => some (7*n)
  | .days => some n
  | .hours => none

def Count (v : ShortMonth) (x : Day) (n d : Nat) : UnitOfTime → Prop
  | .years => EndDate v x (12*n) (walk x d)
  | .months => EndDate v x n (walk x d)
  | .weeks => d=7*n
  | .days => d=n
  | .hours => False

theorem length_iff (v x n d u) (ok : Valid x) (pos : 0<n) :
    length v x n u=some d ↔ Count v x n d u := by
  cases u with
  | years => exact month_iff _ _ _ _ ok (by omega)
  | months => exact month_iff _ _ _ _ ok pos
  | weeks | days | hours => simp [length,Count,eq_comm]

theorem count_pos (v x n d u) (ok : Valid x) (pos : 0<n) (h : Count v x n d u) : 0<d := by
  rw [←length_iff v x n d u ok pos] at h
  have monthly (k) (g : 0<k) (m : addMonths v x k=some d) : 0<d := by
    unfold addMonths at m
    split at m
    · cases m; exact positive x k ok g
    contradiction
  cases u with
  | years => exact monthly (12*n) (by omega) h
  | months => exact monthly n pos h
  | weeks | days | hours => simp [length] at h <;> omega

def endHour (t : Moment) (n : Nat) : Moment :=
  let total := t.pos+60*n
  ⟨t.day+total/1440,total%1440⟩

theorem hour_iff (t n r) : endHour t n=r ↔
    r.pos<1440 ∧ Hours.minute r=Hours.minute t+60*n := by
  cases r
  simp [endHour,Hours.minute]
  omega

theorem onHour (t n) (start : t.pos<1440) (pos : 0<n) :
    Hours.phase ⟨.contract,t,n⟩ (endHour t n)=.now ∧
      ∀ r, r.pos<1440 → Hours.minute (endHour t n)<Hours.minute r →
        Hours.phase ⟨.contract,t,n⟩ r≠.now := by
  obtain ⟨limit,step⟩ := (hour_iff t n _).mp rfl
  constructor
  · rw [Hours.current]
    exact ⟨start,limit,pos,by dsimp only; omega,Nat.le_of_eq step⟩
  intro r _ later now
  have le := (Hours.current _ _).mp now |>.2.2.2.2
  change Hours.minute r≤Hours.minute t+60*n at le
  omega

inductive Result where
  | invalidMinute
  | absentNumber (index requested : Nat)
  | interval (w : Window) (last : Day)
  | clock (last : Moment) (date : Day)
  deriving DecidableEq, Repr

def endIndex (x : Day) (n : Nat) (u : UnitOfTime) :=
  x.index+(if u=.years then 12*n else n)

def finish (epoch : Day) (v : ShortMonth) (t : Moment) (n : Nat) (u : UnitOfTime) :=
  let x := walk epoch t.day
  if u=.hours then
    if t.pos<1440 then Result.clock (endHour t n) (walk epoch (endHour t n).day)
    else .invalidMinute
  else match length v x n u with
    | some d => .interval (after t.day d) (walk epoch (t.day+d))
    | none => .absentNumber (endIndex x n u) x.number

theorem interval_iff (epoch v t n u w y) (good : Valid epoch) (pos : 0<n) :
    finish epoch v t n u=.interval w y ↔
    ∃ d, Count v (walk epoch t.day) n d u ∧ w.start=t.day+1 ∧
      w.last=t.day+d ∧ y=walk epoch w.last := by
  simp only [←length_iff _ _ _ _ _ (walkValid _ good _) pos]
  by_cases h : u=.hours
  · subst u; simp [finish,length]; split <;> simp
  cases w
  cases q : length v (walk epoch t.day) n u with
  | none => simp [finish,h,q]
  | some d =>
    simp [finish,h,q,after]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl,rfl⟩
    rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem clock_iff (epoch v t n u r y) :
    finish epoch v t n u=.clock r y ↔
      u=.hours ∧ t.pos<1440 ∧ r.pos<1440 ∧
      Hours.minute r=Hours.minute t+60*n ∧ y=walk epoch r.day := by
  by_cases h : u=.hours
  · simp only [finish,h,if_true,true_and]
    split
    · rename_i good
      simp only [good,true_and,Result.clock.injEq,←and_assoc,←hour_iff]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
      rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rename_i bad; simp [bad]
  cases q : length v (walk epoch t.day) n u <;> simp [finish,h,q]

theorem missing_iff (epoch v t n u i d) :
    finish epoch v t n u=.absentNumber i d ↔
      (u=.years ∨ u=.months) ∧ v=.unresolved ∧
      i=endIndex (walk epoch t.day) n u ∧ d=(walk epoch t.day).number ∧ size i<d := by
  let x := walk epoch t.day
  have fact (ne : u≠.hours) : length v x n u=none ↔
      (u=.years ∨ u=.months) ∧ v=.unresolved ∧ size (endIndex x n u)<x.number := by
    cases u <;> simp_all [length,short_iff,endIndex]
  constructor
  · intro h
    unfold finish at h
    dsimp only at h
    split at h
    · split at h <;> contradiction
    rename_i ne
    split at h
    · contradiction
    rename_i empty
    obtain ⟨a,b,c⟩ := (fact ne).mp empty
    cases h
    exact ⟨a,b,rfl,rfl,c⟩
  rintro ⟨u',v',rfl,rfl,lt⟩
  have ne : u≠.hours := by rcases u' with rfl|rfl <;> decide
  have e := (fact ne).mpr ⟨u',v',lt⟩
  change length v (walk epoch t.day) n u=none at e
  simp [finish,ne,e]
end Dogma.Timing.Civil
