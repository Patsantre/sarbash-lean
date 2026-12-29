import Dogma.Knowledge



set_option autoImplicit false
namespace Dogma.Usual
variable {α : Type}

def tally (score : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => (if score x then 1 else 0) + tally score xs

theorem cardinal (score : α → Bool) (xs : List α) :
    tally score xs=(xs.filter score).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : score x <;> simp [tally,e,ih,List.filter,Nat.add_comm]

def completion (xs : List α) (o : α → Option Bool) (p : α → Bool) :=
  ∀ x∈xs, ∀ b, o x=some b → p x=b

def fill (o : α → Option Bool) (b : Bool) (x : α) := (o x).getD b

theorem realizes (xs : List α) (o : α → Option Bool) (b : Bool) :
    completion xs o (fill o b) := by
  intro x _ c e
  simp [fill,e]

theorem span {xs : List α} {o : α → Option Bool} {p}
    (h : completion xs o p) :
    tally (fill o false) xs ≤ tally p xs ∧ tally p xs ≤ tally (fill o true) xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    have t : completion xs o p := fun y u => h y (List.mem_cons.mpr (.inr u))
    obtain ⟨a,b⟩ := ih t
    have l : (if fill o false x then 1 else 0) ≤ (if p x then 1 else 0) ∧
        (if p x then 1 else 0) ≤ (if fill o true x then 1 else 0) := by
      cases k : o x with
      | none => cases p x <;> simp [fill,k]
      | some c => rw [h x (by simp) c k]; simp [fill,k]
    exact ⟨Nat.add_le_add l.1 a,Nat.add_le_add l.2 b⟩

def greater (xs : List α) (p : α → Bool) := decide (xs.length < 2 * tally p xs)

def estimate (xs : List α) (o : α → Option Bool) :=
  Evidence.conclude [false,true] (fun b => greater xs (fill o b))

theorem exact_bounds (xs : List α) (o : α → Option Bool) (b : Bool) :
    (estimate xs o).allows b=true ↔
    ∃ p, completion xs o p ∧ greater xs p=b := by
  rw [estimate,Evidence.conclude_iff]
  constructor
  · rintro ⟨z,_,h⟩
    exact ⟨fill o z,realizes xs o z,h⟩
  · rintro ⟨p,h,e⟩
    obtain ⟨l,u⟩ := span h
    cases b
    · refine ⟨false,by simp,?_⟩
      simp [greater] at e ⊢
      omega
    · refine ⟨true,by simp,?_⟩
      simp [greater] at e ⊢
      omega

def assess (xs : List α) (o : α → Option Bool) :=
  if xs.isEmpty then none else some (estimate xs o)

theorem empty (xs : List α) o : assess xs o=none ↔ xs=[] := by
  cases xs <;> simp [assess,List.isEmpty]

theorem allowed (xs : List α) (o : α → Option Bool) b :
    (∃ t, assess xs o=some t ∧ t.allows b=true) ↔
    xs≠[] ∧ ∃ p, completion xs o p ∧ greater xs p=b := by
  cases xs <;> simp [assess,exact_bounds,List.isEmpty]

theorem certain (xs : List α) (o : α → Option Bool) :
    assess xs o=some .yes ↔
      xs≠[] ∧ ∀ p, completion xs o p → xs.length < 2 * (xs.filter p).length := by
  have e := allowed xs o false
  simp [greater,cardinal] at e
  have k := empty xs o
  cases t : assess xs o with
  | none => simp_all
  | some r =>
    have n : xs≠[] := fun f => by rw [f] at t; contradiction
    have w : r≠.conflict := by
      have z := (allowed xs o (greater xs (fill o false))).mpr
        ⟨n,_,realizes xs o false,rfl⟩
      rw [t] at z
      rintro rfl
      simp [Evidence.allows] at z
    cases r <;> simp_all [Evidence.allows] <;> omega

end Dogma.Usual
