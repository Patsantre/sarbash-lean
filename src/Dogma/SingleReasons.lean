import Dogma.RequiredGround




set_option autoImplicit false
namespace Dogma.SingleConform.Reasons
open Dogma Dogma.SingleConform Dogma.Standard Dogma.Standard.Conform
variable {α : Type}

def positions (v : Fallback) (qs : List (Question α)) (a : α) : List Nat :=
  ((qs.enum.filter (fun iq => misses v iq.2 a))).map Prod.fst

private theorem locate (qs : List (Question α)) (q : Question α) (i start : Nat) :
    (start + i, q) ∈ qs.enumFrom start ↔ qs.get? i = some q := by
  induction qs generalizing i start with
  | nil => simp
  | cons t ts ih =>
    cases i with
    | zero =>
      have bound (xs : List (Question α)) (n : Nat) (h : start < n) :
          (start,q) ∉ xs.enumFrom n := by
        induction xs generalizing n with
        | nil => simp
        | cons x xs step =>
          simp [Nat.ne_of_lt h,step (n+1) (Nat.lt_trans h (Nat.lt_succ_self n))]
      simp [bound ts (start+1) (Nat.lt_succ_self _),eq_comm]
    | succ i =>
      rw [List.enumFrom_cons,List.mem_cons,List.get?_cons_succ]
      have ne : start + i.succ ≠ start := by omega
      have eq : start + i.succ = start+1+i := by omega
      simp only [Prod.mk.injEq,ne,false_and,false_or]
      rw [eq]
      exact ih i (start+1)

theorem atIndex (v : Fallback) (qs : List (Question α)) (a : α) (i : Nat) :
    i ∈ positions v qs a ↔ ∃ q, qs.get? i = some q ∧ Miss v q a := by
  simp only [positions,List.mem_map,List.mem_filter,List.enum,misses_iff]
  have key (q : Question α) : (i,q) ∈ qs.enumFrom 0 ↔ qs.get? i = some q := by
    simpa using locate qs q i 0
  constructor
  · rintro ⟨⟨j,q⟩,⟨m,bad⟩,rfl⟩
    exact ⟨q,(key q).mp m,bad⟩
  · rintro ⟨q,m,bad⟩
    exact ⟨(i,q),⟨(key q).mpr m,bad⟩,rfl⟩

theorem refusal (v : Fallback) (qs : List (Question α)) (a : α) :
    judge v qs a = .no ↔ ∃ i, i ∈ positions v qs a := by
  rw [no_iff]
  constructor
  · rintro ⟨q,m,bad⟩
    obtain ⟨⟨i,h⟩,e⟩ := List.mem_iff_get.mp m
    exact ⟨i,(atIndex ..).mpr ⟨q,List.get?_eq_some.mpr ⟨h,e⟩,bad⟩⟩
  · rintro ⟨i,m⟩
    obtain ⟨q,p,bad⟩ := (atIndex ..).mp m
    obtain ⟨h,e⟩ := List.get?_eq_some.mp p
    exact ⟨q,List.mem_iff_get.mpr ⟨⟨i,h⟩,e⟩,bad⟩

open Dogma.SingleConform.Instruction.Tests (delivery questionsFor terms unknown choice)
theorem changedPlace :
    let late := { delivery 5 1 with place := 12 }
    let timely := { delivery 5 0 with place := 12 }
    positions .jointly (questionsFor terms) late = [3,4] ∧
    positions .jointly (questionsFor unknown) late = [3] ∧
    positions .jointly (questionsFor unknown) timely = [] ∧
    judge .jointly (questionsFor unknown) timely = .unknown ∧
    positions .anyRule (questionsFor choice) timely = [] ∧
    judge .anyRule (questionsFor choice) timely = .yes := by
  repeat' first | apply And.intro | rfl



theorem identifies (v : Fallback) (qs : List (Question α)) (a : α) (i : Nat)
    (m : i ∈ positions v qs a) :
    ∃ q, qs.get? i = some q ∧ Miss v q a ∧ ∀ r, qs.get? i = some r → r = q := by
  obtain ⟨q,h,d⟩ := (atIndex ..).mp m
  exact ⟨q,h,d,fun _ k => Option.some.inj (k.symm.trans h)⟩

theorem silence (v : Fallback) (qs : List (Question α)) (a : α) :
    positions v qs a = [] ↔ judge v qs a ≠ .no := by
  rw [ne_eq,refusal]
  cases positions v qs a with
  | nil => simp
  | cons i l => exact iff_of_false (by simp) (fun h => h ⟨i,.head _⟩)




theorem sameQuestions (v : Fallback) (qs rs : List (Question α)) (a : α)
    (same : ∀ q, q ∈ qs ↔ q ∈ rs) :
    (judge v qs a = .no ↔ judge v rs a = .no) ∧
    (judge v qs a = .yes ↔ judge v rs a = .yes) := by
  simp only [no_iff,yes_iff,Meets,same,and_self]

theorem repeated :
    let q := term (fun e => e.act.time.through terms.due)
    let late := delivery 5 1
    let onTime := delivery 5 0
    positions .jointly [q] late = [0] ∧
    positions .jointly [q,q] late = [0,1] ∧
    judge .jointly [q,q] late = judge .jointly [q] late ∧
    positions .jointly [q,q] onTime = [] ∧
    judge .jointly [q,q] onTime = .yes := by
  repeat' first | apply And.intro | rfl

end Dogma.SingleConform.Reasons
