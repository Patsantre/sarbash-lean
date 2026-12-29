import Dogma.AssignmentRecord
set_option autoImplicit false
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record
open Cession

def select (x : Docket) (d : Receipt) (r : Option Register)
    (n : Item Statement) : Option (Share × Bal) :=
  if accept x d r then
    match act (atBirth x (last x)) n with
    | .ok (.ok (.posted s z)) => some (s,z)
    | _ => none
  else none

def available (x : Docket) (d : Receipt) (r : Option Register) : Evidence :=
  if accept x d r then
    match possible (atBirth x (last x)) with
    | .ok (.ok .yes) => .yes
    | _ => .unknown
  else .unknown

theorem plan (x d r n s z) : select x d r n=some (s,z) ↔
    Enough x d r ∧ ∀ a, fits x a=true → Permitted (atBirth x a) n s z := by
  by_cases h : Enough x d r
  · rw [←all x n s z (cut x d h.1)]
    simp only [select,(enough ..).mpr h,if_true,h,true_and]
    cases act (atBirth x (last x)) n with
    | error => simp
    | ok k => cases k with
      | error => simp
      | ok e => cases e <;> simp
  · simp [select,enough,h]

theorem consistent (x d r) : available x d r=.yes ↔ ∃ n s z, select x d r n=some (s,z) := by
  have h : available x d r=.yes ↔ Enough x d r ∧
      possible (atBirth x (last x))=.ok (.ok .yes) := by
    rw [←enough]
    unfold available
    cases accept x d r <;> simp
    cases possible (atBirth x (last x)) with
    | error => simp
    | ok k => cases k with
      | error => simp
      | ok e => cases e <;> simp
  rw [h,possibility]
  constructor
  · rintro ⟨w,n,s,z,k⟩
    exact ⟨n,s,z,(plan ..).mpr ⟨w,fun a v => transfer x a _ n s z v (cut x d w.1) k⟩⟩
  · rintro ⟨n,s,z,k⟩
    obtain ⟨w,p⟩ := (plan ..).mp k
    exact ⟨w,n,s,z,p (last x) (show (last x).through (last x)=true by simp [Moment.through])⟩

theorem cover (x d r) : available x d r=.yes ↔
    Enough x d r ∧ ∀ a, fits x a=true → ∃ n s z, Permitted (atBirth x a) n s z := by
  rw [consistent]
  constructor
  · rintro ⟨n,s,z,h⟩
    obtain ⟨k,u⟩ := (plan ..).mp h
    exact ⟨k,fun a p => ⟨n,s,z,u a p⟩⟩
  · rintro ⟨k,u⟩
    obtain ⟨n,s,z,v⟩ := u (last x) (show (last x).through (last x)=true by simp [Moment.through])
    exact ⟨n,s,z,(plan ..).mpr ⟨k,fun a h => transfer x a _ n s z h (cut x d k.1) v⟩⟩

theorem conserves (x d n) :
    select x d none n=applyBy x d n ∧ available x d none=possibleBy x d := by
  unfold select available applyBy possibleBy
  rw [solo]
  cases h : usable x d with
  | false => simp
  | true =>
    have e := ((same ..).mp ((usable_iff ..).mp h)).2
    rw [e]
    exact ⟨rfl,rfl⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Bound.Record
