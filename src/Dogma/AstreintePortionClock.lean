import Dogma.AstreinteCut



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Portion
open Cut (Entry leTrans reflTime hidden)

def cross (b : Bond) : Nat → Cash → Option Moment
  | _, [] => none
  | n, e :: xs =>
    if b.direct e then
      if n ≤ e.what.units then some e.time else cross b (n-e.what.units) xs
    else cross b n xs

theorem source (b n xs d) (h : cross b n xs = some d) :
    ∃ e ∈ xs, Qualifies b e ∧ e.time=d := by
  induction xs generalizing n with
  | nil => contradiction
  | cons e xs ih =>
    rw [cross] at h
    have tail (k) (g : cross b k xs = some d) :
        ∃ y ∈ e :: xs, Qualifies b y ∧ y.time=d := by
      obtain ⟨y,i,a,c⟩ := ih _ g
      exact ⟨y,List.mem_cons_of_mem _ i,a,c⟩
    split at h
    · next hit =>
      split at h
      · exact ⟨e,List.mem_cons_self ..,(direct_iff ..).mp hit,Option.some.inj h⟩
      · exact tail _ h
    · exact tail _ h



theorem reached (b : Bond) (xs : Cash) (n : Nat) (t : Moment)
    (ord : Trace.Admissible xs) (pos : 0<n) :
    (∃ d, cross b n xs=some d ∧ d.through t=true) ↔ n ≤ volume b t xs := by
  induction ord generalizing n with
  | nil => simp [cross,volume]; omega
  | cons e xs _rest sep ih =>
    have earlier (k d) (a : cross b k xs=some d) (u : d.through t=true) :
        e.time.through t=true := by
      obtain ⟨y,i,_,rfl⟩ := source _ _ _ _ a
      have v := (sep y i).2
      simp only [Moment.through_iff] at u ⊢
      omega
    cases g : b.direct e with
    | false => simpa [cross,volume,g] using ih n pos
    | true =>
      by_cases v : n ≤ e.what.units
      · simp only [cross,g,if_true,if_pos v,Option.some.injEq,exists_eq_left',volume,and_true]
        cases a : e.time.through t with
        | true => simp; omega
        | false =>
          have small : ¬ n ≤ volume b t xs := fun u => by
            obtain ⟨d,h,j⟩ := (ih n pos).mpr u
            simp [earlier _ _ h j] at a
          simp [small]
      · simp only [cross,g,if_true,if_neg v,volume,and_true]
        have recStep := ih (n-e.what.units) (by omega)
        constructor
        · rintro ⟨d,h,k⟩
          have f := recStep.mp ⟨d,h,k⟩
          rw [if_pos (earlier _ _ h k)]
          omega
        · intro h
          apply recStep.mpr
          split at h <;> omega

def First (b : Bond) (xs : Cash) (n : Nat) (d : Moment) :=
  (∃ k, Received b d xs k ∧ n≤k) ∧
    ∀ u, u.earlier d=true → ∀ k, Received b u xs k → k<n

theorem first_iff (b xs n d) (ord : Trace.Admissible xs) (pos : 0<n) :
    cross b n xs=some d ↔ First b xs n d := by
  simp only [First,←received_iff,exists_eq_left',forall_eq']
  constructor
  · intro h
    refine ⟨(reached b xs n d ord pos).mp ⟨d,h,reflTime d⟩,?_⟩
    intro u a
    apply Nat.lt_of_not_ge
    intro g
    obtain ⟨v,k,i⟩ := (reached b xs n u ord pos).mpr g
    cases Option.some.inj (k.symm.trans h)
    simp [hidden _ _ a] at i
  · rintro ⟨a,k⟩
    obtain ⟨u,h,j⟩ := (reached b xs n d ord pos).mpr a
    rcases Moment.total u d with x|rfl|x
    · exact (Nat.not_le_of_lt (k u x)
        ((reached b xs n u ord pos).mp ⟨u,h,reflTime u⟩)).elim
    · exact h
    · simp [hidden _ _ x] at j


theorem visibleVolume (b : Bond) (xs : Cash) (t u : Moment) (k : u.through t=true) :
    volume b u (xs.filter (fun e => e.time.through t))=volume b u xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases g : e.time.through t with
    | true => simp [List.filter,g,volume,ih]
    | false =>
      have h : e.time.through u≠true := fun l => by simp [leTrans l k] at g
      simp [List.filter,g,volume,h,ih]

theorem unfinished (b : Bond) (xs : Cash) (n : Nat) (t : Moment)
    (ord : Trace.Admissible (xs.filter (fun e => e.time.through t))) (pos : 0<n) :
    cross b n (xs.filter (fun e => e.time.through t))=none ↔ volume b t xs < n := by
  rw [←visibleVolume b xs t t (reflTime _),←Nat.not_le,←reached _ _ _ _ ord pos]
  constructor
  · intro h
    simp [h]
  · intro g
    cases h : cross b n (xs.filter (fun e => e.time.through t)) with
    | none => rfl
    | some d =>
      obtain ⟨e,k,_,rfl⟩ := source _ _ _ _ h
      exact (g ⟨_,h,(List.mem_filter.mp k).2⟩).elim

theorem firstAtCut (b : Bond) (xs : Cash) (n : Nat) (t d : Moment)
    (ord : Trace.Admissible (xs.filter (fun e => e.time.through t))) (pos : 0<n) :
    cross b n (xs.filter (fun e => e.time.through t))=some d ↔
      d.through t=true ∧ First b xs n d := by
  have eq (a : d.through t=true) :
      First b (xs.filter (fun e => e.time.through t)) n d ↔ First b xs n d := by
    simp only [First,←received_iff,exists_eq_left',forall_eq',visibleVolume _ _ _ _ a]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro u
    apply forall_congr'
    intro h
    have k : u.through t=true := by
      rw [Moment.before_iff] at h
      rw [Moment.through_iff] at a ⊢
      omega
    rw [visibleVolume _ _ _ _ k]
  constructor
  · intro h
    obtain ⟨e,i,_,rfl⟩ := source _ _ _ _ h
    have k := (List.mem_filter.mp i).2
    exact ⟨k,(eq k).mp ((first_iff _ _ _ _ ord pos).mp h)⟩
  · exact fun ⟨a,h⟩ => (first_iff _ _ _ _ ord pos).mpr ((eq a).mpr h)

end Dogma.Redress.Nature.Choice.Act.Portion
