import Dogma.EstateList



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs
open Promise Promise.Portfolio

structure Share where
  first : Nat
  second : Nat
  deriving Repr, DecidableEq

def together (s : Share) := s.first+s.second
def leftSum (xs : List Share) := total (xs.map Share.first)
def rightSum (xs : List Share) := total (xs.map Share.second)

def division (z : Result) (f : File) (xs : List Share) :=
  within (xs.map together) (limits f) &&
  decide (leftSum xs ≤ z.held ∧ rightSum xs ≤ z.successor.units)

theorem sumBoth (xs) : total (xs.map together)=leftSum xs+rightSum xs := by
  unfold leftSum rightSum
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map,total,together]
    omega

theorem joint (z f xs) (h : division z f xs=true) :
    leftSum xs≤z.held ∧ rightSum xs≤z.successor.units ∧
      leftSum xs+rightSum xs≤estate f := by
  simp only [division,Bool.and_eq_true,parts,decide_eq_true_eq] at h
  exact ⟨h.2.1,h.2.2,sumBoth xs ▸ ceiling _ _ h.1⟩

def divvy : Nat → List Nat → List Share
  | _,[] => []
  | n,x::xs => ⟨min n x,x-n⟩::divvy (n-x) xs

theorem fill (n ys) : (divvy n ys).map together=ys ∧
    leftSum (divvy n ys)=min n (total ys) := by
  unfold leftSum
  induction ys generalizing n with
  | nil => simp [divvy,total]
  | cons y ys ih =>
    obtain ⟨i,j⟩ := ih (n-y)
    simp only [divvy,List.map,i,List.cons.injEq,and_true,total,together,j]
    omega

theorem feasible (z f a b) :
    (∃ xs, division z f xs=true ∧ leftSum xs=a ∧ rightSum xs=b) ↔
      a≤z.held ∧ b≤z.successor.units ∧ a+b≤estate f := by
  constructor
  · rintro ⟨xs,p,rfl,rfl⟩
    exact joint _ _ _ p
  rintro ⟨l,r,both⟩
  let ys := witness (a+b) (limits f)
  let xs := divvy a ys
  obtain ⟨cap,eq⟩ := attain (a+b) (limits f)
  have size : total ys=a+b := eq.trans (Nat.min_eq_left both)
  obtain ⟨rows,left⟩ := fill a ys
  rw [size,Nat.min_eq_left (Nat.le_add_right a b)] at left
  have right : rightSum xs=b := by
    have s := sumBoth xs
    rw [show xs.map together=ys from rows, size,show leftSum xs=a from left] at s
    omega
  refine ⟨xs,?_,left,right⟩
  rw [division,Bool.and_eq_true,parts,decide_eq_true_eq,show xs.map together=ys from rows,
    show leftSum xs=a from left,right]
  exact ⟨cap,l,r⟩

def payment (c : Cover) (x : DebtBalance) (d : Replacement.Attributes)
    (a t : Moment) (e : Item Delivery) (f : File) :=
  if listed c x a f then Single.process c x d a t e else none

theorem source (c x d a t e f w z) : payment c x d a t e f=some (w,z) ↔
    listed c x a f=true ∧ Single.process c x d a t e=some (w,z) := by
  cases h : listed c x a f <;> simp [payment,h]

def against (z : Result) (r : Row) := {z.successor with debtor:=r.grant.heir}

theorem addressed (c x d a t e f w z r) (h : payment c x d a t e f=some (w,z))
    (m : r∈f.rows) :
    Mortal.acquire (account x f) r.grant a a true=some (came x r) ∧
    against z r={came x r with creditor:=c.guaranty.surety,units:=z.successor.units} ∧
    (against z r).debtor≠(against z r).creditor ∧
    Mortal.limit (account x f) r.grant (against z r)=min z.successor.units (usable r) := by
  obtain ⟨ok,orig⟩ := (source ..).mp h
  obtain ⟨_,take,_,apart,_⟩ := (each _ _ _ _ ok).2.2 _ m
  have id := (Single.identity _ _ _ _ _ _ _ _ orig).1
  have agree : against z r={came x r with creditor:=c.guaranty.surety,units:=z.successor.units} := by
    unfold against
    conv => lhs; rw [id]
    rfl
  refine ⟨take,agree,?_,?_⟩
  · rw [agree]; exact apart
  rfl

theorem shortage (c x d a t e f w z xs) (h : payment c x d a t e f=some (w,z))
    (m : division z f xs=true) :
    x.due-estate f ≤ z.held-leftSum xs+(z.successor.units-rightSum xs) ∧
    ((∃ ys, division z f ys=true ∧ leftSum ys=z.held ∧ rightSum ys=z.successor.units)
      ↔ x.due≤estate f) := by
  obtain ⟨_,_,_,_,_,_,_,sz,_⟩ := Single.credited _ _ _ _ _ _ _ _ ((source ..).mp h).2
  have k := joint _ _ _ m
  rw [feasible]
  omega
end Dogma.Personal.Transfer.Heirs
