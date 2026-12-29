import Dogma.MeansSeveralInventory
set_option autoImplicit false

namespace Dogma.Secondary.Means.Instant.Several
open Offset




def capacity (f : File) (s : Register.Ledger) : Way → Nat
  | .net d => ceiling f.law d f.time s (version d)
  | .bank b => debit f.main.b b f.time true (b.order.permit == .yes) (Register.room s f.main)



def Usable (f : File) (s : Register.Ledger) (w : Way) (n : Nat) : Prop :=
  n=0 ∨ 0<n ∧ match w with
    | .net d => ∃ requested out, Hearing.applyLimit f.law.hearing
        (trial f.law d f.time requested (version d)) f.time (initial d s)=some out ∧ out.net=n
    | .bank b => DueFrom f.main.b b f.time ∧ b.order.permit=.yes ∧
        n ≤ Register.room s f.main ∧ n ≤ b.funds.amount

theorem usable_iff (f : File) (s : Register.Ledger) (w : Way) (n : Nat) :
    Usable f s w n ↔ n ≤ capacity f s w := by
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp [Usable]
  cases w with
  | net d =>
    simp only [Usable,Nat.ne_of_gt pos,false_or,pos,true_and,capacity]
    exact (realizable _ _ _ _ _ _ pos).symm
  | bank b =>
    simp [Usable,capacity,Nat.ne_of_gt pos,pos,debit_iff _ _ _ _ _ _ _ pos]

theorem individual (f : File) (s : Register.Ledger) (w : Way) (h : Filed f w) :
    capacity f s w ≤ Register.room s f.main := by
  cases w with
  | net d =>
    have q : d.principal=f.main := h.1
    rw [capacity,←q]
    exact (Nat.le_min.mp (Instant.bounded ..)).2
  | bank b => exact stillCounts _ _ _ _ _ _ _ (Nat.le_refl _)



inductive Split {α : Type} (allowed : α → Nat → Prop) : List α → Nat → Prop where
  | nil : Split allowed [] 0
  | cons {a as x y} (head : allowed a x) (tail : Split allowed as y) :
      Split allowed (a::as) (x+y)

def sumBy {α : Type} (value : α → Nat) : List α → Nat
  | [] => 0
  | a::as => value a + sumBy value as

theorem split_iff {α : Type} (allowed : α → Nat → Prop) (value : α → Nat)
    (valid : ∀ a n, allowed a n ↔ n ≤ value a) (xs : List α) (n : Nat) :
    Split allowed xs n ↔ n ≤ sumBy value xs := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro h
      cases h
      exact Nat.zero_le _
    · intro h
      rw [sumBy] at h
      rw [Nat.eq_zero_of_le_zero h]
      exact .nil
  | cons a xs ih =>
    rw [sumBy]
    constructor
    · intro h
      cases h with
      | cons head tail => exact Nat.add_le_add ((valid ..).mp head) ((ih _).mp tail)
    · intro h
      have eq : n = min n (value a) + (n-value a) := by omega
      rw [eq]
      exact .cons ((valid ..).mpr (Nat.min_le_right ..)) ((ih _).mpr (by omega))

def poolMax (f : File) (s : Register.Ledger) (g : Pool) :=
  min g.budget (sumBy (fun r => capacity f s r.way) g.rows)

def Draw (f : File) (s : Register.Ledger) (g : Pool) (n : Nat) :=
  n ≤ g.budget ∧ Split (fun r : Entry => Usable f s r.way) g.rows n

theorem draw_iff (f : File) (s : Register.Ledger) (g : Pool) (n : Nat) :
    Draw f s g n ↔ n ≤ poolMax f s g := by
  rw [Draw,poolMax,Nat.le_min,split_iff _ (fun r : Entry => capacity f s r.way)
    (fun r => usable_iff f s r.way)]



def Plan (f : File) (s : Register.Ledger) (n : Nat) :=
  n ≤ Register.room s f.main ∧ Split (Draw f s) f.inventory.pools n

def maximum (f : File) (s : Register.Ledger) :=
  min (Register.room s f.main) (sumBy (poolMax f s) f.inventory.pools)

theorem plan_iff (f : File) (s : Register.Ledger) (n : Nat) :
    Plan f s n ↔ n ≤ maximum f s := by
  rw [Plan,maximum,Nat.le_min,split_iff _ _ (draw_iff f s)]

theorem greatest (f : File) (s : Register.Ledger) (n : Nat) :
    n=maximum f s ↔ Plan f s n ∧ ∀ m, Plan f s m → m ≤ n := by
  simp only [plan_iff]
  exact ⟨fun e => by rw [e]; exact ⟨Nat.le_refl _,fun _ h => h⟩,
    fun h => Nat.le_antisymm h.1 (h.2 _ (Nat.le_refl _))⟩



def budgets (f : File) (s : Register.Ledger) :=
  f.inventory.pools.all fun g => g.rows.all fun r => decide (capacity f s r.way ≤ g.budget)

def Coherent (f : File) (s : Register.Ledger) :=
  ∀ g ∈ f.inventory.pools, ∀ r ∈ g.rows, ∀ n, Usable f s r.way n → n ≤ g.budget

theorem budgets_iff (f : File) (s : Register.Ledger) :
    budgets f s=true ↔ Coherent f s := by
  simp only [budgets,List.all_eq_true,decide_eq_true_eq,Coherent,usable_iff]
  exact ⟨fun h g m r e _ k => Nat.le_trans k (h g m r e),
    fun h g m r e => h g m r e _ (Nat.le_refl _)⟩



def Allowed (v : Means.Reading) (f : File) (s : Register.Ledger) (x z : Nat) :=
  z ≤ f.docket.relation.bound ∧ z ≤ x ∧
    match v with
    | .uncovered => ∀ n, Plan f s n → z+n ≤ x
    | .exhaust => ¬ Plan f s 1
    | .complete => ¬ Plan f s x

theorem allowed_iff (v : Means.Reading) (f : File) (s : Register.Ledger) (x z : Nat)
    (pos : 0<z) :
    Allowed v f s x z ↔ z ≤ min f.docket.relation.bound (access v x (maximum f s)) := by
  rw [Nat.le_min,size _ _ _ _ pos]
  cases v <;> simp [Allowed,plan_iff]
  · intro _ _
    exact ⟨fun h => h _ (Nat.le_refl _),fun h _ e => Nat.le_trans (Nat.add_le_add_left e _) h⟩
  · omega

theorem shortage (f : File) (s : Register.Ledger) (x : Nat)
    (partialUse : Plan f s 1) (lack : ¬Plan f s x) :
    access .uncovered x (maximum f s)=x-maximum f s ∧
    0 < access .uncovered x (maximum f s) ∧
    access .exhaust x (maximum f s)=0 ∧
    access .complete x (maximum f s)=x := by
  simp only [plan_iff] at partialUse lack
  simp [access,lack,show maximum f s≠0 by omega]
  omega

theorem barrier (v : Means.Reading) (f : File) (s : Register.Ledger) (x : Nat)
    (all : Plan f s x) :
    min f.docket.relation.bound (access v x (maximum f s))=0 := by
  rw [(endpoints ..).2.1 ((plan_iff ..).mp all)]
  simp

end Dogma.Secondary.Means.Instant.Several
