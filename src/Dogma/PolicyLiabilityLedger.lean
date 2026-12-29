import Dogma.PolicyLiabilitySplit
set_option autoImplicit false
namespace Dogma.Cession.Policy.Liability



structure Row where
  uid : Key
  received : Item Delivery
  transfer : Option Share
  deriving Repr, DecidableEq

def record (f : Claim) (yes : Bool) (n : Nat) (x : Tranche) : Row :=
  ⟨x.uid,x.receipt,if yes ∧ 0<n then some (partAt f x n) else none⟩

def rest (yes : Bool) (n : Nat) (amount : Nat) := if yes then n-amount else n

def ledger (f : Claim) (yes : Bool) : Nat → List Tranche → List Row
  | _,[] => []
  | n,x::xs => record f yes n x :: ledger f yes (rest yes n x.receipt.what.units) xs

def Entry (f : Claim) (t : Moment) (yes : Bool) (n : Nat) (x : Tranche)
    (y : Row) : Prop :=
  y.uid=x.uid ∧ y.received=x.receipt ∧
    ((y.transfer=none ∧ (yes=false ∨ n=0)) ∨
    (yes=true ∧ ∃ s, y.transfer=some s ∧ Change (reduced f n) (eventAt f x n) t true s))

def moved (y : Row) := (y.transfer.map (·.acquired.b.units)).getD 0

theorem moved_eq (f yes n x) :
    moved (record f yes n x) = if yes then min n x.receipt.what.units else 0 := by
  cases yes <;> cases n <;> simp [moved,record,partAt,Cession.splitAt]

theorem line {d f x t} (c : Connected d f) (w : Received f x) (v : x.known.through t=true)
    (yes n y) : record f yes n x=y ↔ Entry f t yes n x y := by
  cases y with
  | mk i r u =>
    have exactOne (z) : Change (reduced f n) (eventAt f x n) t true z ↔
        0<n ∧ z=partAt f x n := (change_iff ..).symm.trans (exact_part c w v)
    cases yes <;> cases n <;> simp [record,Entry,exactOne,eq_comm]


inductive Course (f : Claim) (t : Moment) (yes : Bool) :
    Nat → List Tranche → List Row → Prop
  | nil {n} : Course f t yes n [] []
  | cons {n x xs y ys} : Entry f t yes n x y →
      Course f t yes (n-moved y) xs ys → Course f t yes n (x::xs) (y::ys)

theorem course_iff {d f t} (c : Connected d f) (yes n xs ys)
    (good : ∀ x ∈ xs, Received f x ∧ x.known.through t=true) :
    ledger f yes n xs=ys ↔ Course f t yes n xs ys := by
  induction xs generalizing n ys with
  | nil => exact ⟨by rintro rfl; exact .nil,by intro h; cases h;rfl⟩
  | cons x xs ih =>
    obtain ⟨w,v⟩ := good x (by simp)
    have sub : ∀ a ∈ xs, Received f a ∧ a.known.through t=true :=
      fun a m => good a (List.mem_cons_of_mem _ m)
    have e : n-moved (record f yes n x)=rest yes n x.receipt.what.units := by
      rw [moved_eq];cases yes <;> simp [rest] <;> omega
    constructor
    · rintro rfl
      rw [ledger]
      refine .cons ((line c w v ..).mp rfl) ?_
      rw [e]; exact (ih _ _ sub).mp rfl
    · intro h
      cases h with
      | cons j k =>
        rw [←(line c w v ..).mpr j] at k ⊢
        rw [e] at k
        rw [ledger,(ih _ _ sub).mpr k]

def total : List Row → Nat
  | [] => 0
  | r::rs => moved r + total rs

theorem count_all (f y n xs) :
    total (ledger f y n xs) = if y then min n (given xs) else 0 := by
  induction xs generalizing n with
  | nil => simp [total,ledger,given]
  | cons x xs ih =>
    rw [ledger,total,moved_eq,ih,given]
    cases y <;> simp [rest] <;> omega

theorem preserve (f yes n xs) :
    (ledger f yes n xs).map Row.received = xs.map Tranche.receipt ∧
    total (ledger f yes n xs) + rest yes n (given xs)=n := by
  refine ⟨?_,?_⟩
  · induction xs generalizing n with
    | nil => rfl
    | cons x xs ih => rw [ledger,List.map_cons,ih]; rfl
  · rw [count_all]; cases yes <;> simp [rest] <;> omega

theorem onePlan (f yes n xs ys) :
    ledger f yes n (xs++ys) =
    ledger f yes n xs ++ ledger f yes (n-total (ledger f yes n xs)) ys := by
  induction xs generalizing n with
  | nil => simp [ledger,total]
  | cons x xs ih =>
    rw [List.cons_append,ledger,ledger,List.cons_append,ih,total,moved_eq]
    have h : n-((if yes then min n x.receipt.what.units else 0)+
        total (ledger f yes (rest yes n x.receipt.what.units) xs)) =
        rest yes n x.receipt.what.units-total (ledger f yes (rest yes n x.receipt.what.units) xs) := by
      cases yes <;> simp [rest] <;> omega
    rw [h]

end Dogma.Cession.Policy.Liability
