import Dogma.PromiseKinds




set_option autoImplicit false
namespace Dogma.Personal.Promise.Portfolio

def total : List Nat → Nat
  | [] => 0
  | a::xs => a+total xs

def within : List Nat → List Nat → Bool
  | [],[] => true
  | a::xs,b::ys => decide (a≤b) && within xs ys
  | _,_ => false

inductive Portions : List Nat → List Nat → Prop
  | nil : Portions [] []
  | add {a b : Nat} {xs ys : List Nat} (fits : a≤b) (tail : Portions xs ys) :
      Portions (a::xs) (b::ys)

theorem parts (xs ys) : within xs ys=true ↔ Portions xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨fun _ => .nil,fun _ => rfl⟩
    exact by constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys
    · exact by constructor <;> intro h <;> cases h
    simp only [within,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun h => .add h.1 h.2,fun h => by cases h with | add a b => exact ⟨a,b⟩⟩

theorem ceiling (xs ys) (h : Portions xs ys) : total xs≤total ys := by
  induction h with
  | nil => exact Nat.le_refl 0
  | add h _ ih => exact Nat.add_le_add h ih

def witness : Nat → List Nat → List Nat
  | _,[] => []
  | n,y::ys => min n y :: witness (n-y) ys

theorem attain (n ys) : Portions (witness n ys) ys ∧
    total (witness n ys)=min n (total ys) := by
  induction ys generalizing n with
  | nil => exact ⟨.nil,by simp [witness,total]⟩
  | cons y ys ih =>
    obtain ⟨p,s⟩ := ih (n-y)
    exact ⟨.add (Nat.min_le_right ..) p,by simp only [witness,total,s];omega⟩

def check (n : Nat) (ys xs : List Nat) :=
  within xs ys && total xs==min n (total ys)

def Maximal (n : Nat) (ys xs : List Nat) :=
  Portions xs ys ∧ total xs≤n ∧
  ∀ z, Portions z ys → total z≤n → total z≤total xs

theorem all (n ys xs) : check n ys xs=true ↔ Maximal n ys xs := by
  simp only [check,Bool.and_eq_true,parts,beq_iff_eq]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,h ▸ Nat.min_le_left ..,?_⟩
    intro z q v
    rw [h]
    exact Nat.le_min.mpr ⟨v,ceiling _ _ q⟩
  rintro ⟨p,h,u⟩
  obtain ⟨q,v⟩ := attain n ys
  have w := u _ q (by rw [v];exact Nat.min_le_left ..)
  have d := ceiling _ _ p
  exact ⟨p,by omega⟩

theorem live (n ys) : check n ys (witness n ys)=true := by
  simp [check,parts,attain]

theorem both (c : Cover) (x y : DebtBalance) (t a b n u v)
    (cap : c.guaranty.totalPaymentLimit=some n)
    (dx : x.principal.key≠y.principal.key) (cu : x.currency=y.currency)
    (p : recover c x t=some u) (q : recover c y t=some v) :
    check (n-c.spent) [x.due,y.due] [a,b]=true ↔ (a,b) ∈ allocate c x y t := by
  rw [allocate_iff]
  simp [dx,cu,cap,p,q,check,total,within,and_assoc]
end Dogma.Personal.Promise.Portfolio
