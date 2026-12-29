import Dogma.MixedPaymentLedger



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Amount.PieceOrder
open Components MixedPayment

structure Lot where
  kind : Line
  cap : Nat
  deriving DecidableEq, Repr

def zero : Parts := ⟨0,0,0,0⟩
def add (a b : Parts) : Parts := pack fun i => value a i + value b i
def sub (a b : Parts) : Parts := pack fun i => value a i - value b i
def item (l : Line) (q : Nat) : Parts := pack fun i => if i=l then q else 0

@[simp] theorem nilValue (i) : value zero i=0 := by cases i <;> rfl
@[simp] theorem addValue (x y i) : value (add x y) i=value x i+value y i := by simp [add]
@[simp] theorem subValue (x y i) : value (sub x y) i=value x i-value y i := by simp [sub]
@[simp] theorem itemValue (l q i) : value (item l q) i=(if i=l then q else 0) := by simp [item]

theorem sumAdd (a b : Parts) : (add a b).total = a.total + b.total := by
  simp [Parts.total,add,value,pack]; omega
theorem sumItem (l n) : (item l n).total=n := by
  cases l <;> simp [Parts.total,item,value,pack]

def size : List Lot → Nat
  | [] => 0
  | a::xs => a.cap + size xs

def total : List Lot → Parts
  | [] => zero
  | a::xs => add (item a.kind a.cap) (total xs)

theorem sumAll (xs) : (total xs).total=size xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => rw [total,sumAdd,sumItem,ih,size]


def atAmount : List Lot → Nat → Parts
  | [],_ => zero
  | a::xs,n => add (item a.kind (min n a.cap)) (atAmount xs (n-a.cap))



inductive Funded : List Lot → Nat → Parts → Prop
  | empty : Funded [] 0 zero
  | next {xs rest z} (e : Lot) (p : Nat) (cap : p ≤ e.cap)
      (first : 0 < rest → p=e.cap) (tail : Funded xs rest z) :
      Funded (e::xs) (p+rest) (add (item e.kind p) z)

theorem Funded.invert {xs n p} (h : Funded xs n p) :
    n≤size xs ∧ atAmount xs n=p := by
  induction h with
  | empty => exact ⟨Nat.le_refl _,rfl⟩
  | @next xs r z e p cap first _ ih =>
    have a : min (p+r) e.cap=p := by omega
    have b : p+r-e.cap=r := by omega
    exact ⟨by rw [size]; omega,by rw [atAmount,a,b,ih.2]⟩

theorem fills (xs n) (h : n≤size xs) : Funded xs n (atAmount xs n) := by
  induction xs generalizing n with
  | nil =>
    have a : n=0 := Nat.eq_zero_of_le_zero h
    subst n
    exact .empty
  | cons e xs ih =>
    rw [size] at h
    have tail := ih (n-e.cap) (by omega)
    have k := Funded.next e (min n e.cap) (Nat.min_le_right ..) (by omega) tail
    rw [show min n e.cap+(n-e.cap)=n from by omega] at k
    exact k

theorem funded_iff (xs n a) : Funded xs n a ↔ n≤size xs ∧ atAmount xs n=a := by
  refine ⟨Funded.invert,?_⟩
  rintro ⟨h,rfl⟩
  exact fills _ _ h

theorem charged (xs n) (h : n≤size xs) : (atAmount xs n).total=n := by
  suffices ∀ ks p z, Funded ks p z → z.total=p from this xs n _ (fills _ _ h)
  intro ks p z g
  induction g with
  | empty => rfl
  | next _ _ _ _ _ ih => rw [sumAdd,sumItem,ih]

theorem monotone (xs : List Lot) {n m} (le : n≤m) (i : Line) :
    value (atAmount xs n) i ≤ value (atAmount xs m) i := by
  induction xs generalizing n m with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have t := ih (n:=n-a.cap) (m:=m-a.cap) (by omega)
    simp only [atAmount,addValue,itemValue]
    split <;> omega

theorem maximum (xs) : atAmount xs (size xs)=total xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [size,atAmount,Nat.min_eq_right (by omega),Nat.add_sub_cancel_left,ih,total]

theorem blank (xs) : atAmount xs 0=zero := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [atAmount,Nat.zero_sub,ih]
    apply byLine
    intro i
    simp

end Dogma.Amount.PieceOrder
