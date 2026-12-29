import Dogma.PromiseAgreed




set_option autoImplicit false
namespace Dogma.IncomeCap
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)

inductive Target where
  | price
  | only (due : Moment) (face : Nat)
  deriving DecidableEq, Repr

structure Sheet where
  revision : Nat
  saleRevision : Nat
  target : Target
  deriving DecidableEq, Repr


structure Copy where
  signed : Signature
  sheet : Sheet
  deriving DecidableEq, Repr

inductive Reason where
  | otherSecurity
  | riskyPart
  | riskyPeriod
  | personal (m : Motive)
  deriving DecidableEq, Repr

def Reason.asMotive : Reason → Motive
  | .otherSecurity => .other
  | .riskyPart | .riskyPeriod => .risk
  | .personal m => m

structure Papers where
  creditor : Copy
  surety : Copy
  reason : Reason
  side : Option Fee
  deriving DecidableEq, Repr

def Papers.deed (w : Papers) : Writing :=
  ⟨w.creditor.signed,w.surety.signed,w.reason.asMotive,w.side⟩

def attached (w : Papers) (p : Plan) :=
  w.creditor.sheet == w.surety.sheet && w.creditor.sheet.saleRevision == p.signatures.draft


def Signed (w : Papers) (p : Plan) (t : Moment) : Prop :=
  let k := w.creditor.signed
  let g := w.surety.signed
  let b := k.terms
  w.creditor.sheet = w.surety.sheet ∧ w.creditor.sheet.saleRevision = p.signatures.draft ∧
  b.principal = p.price ∧ b.goods = p.goods ∧ b.first = p.first ∧
  b.installment = p.part ∧ b.last = p.last ∧ b = g.terms ∧
  k.who = p.price.creditor ∧ g.who = b.third ∧ p.price.debtor ≠ b.third ∧
  p.price.creditor ≠ b.third ∧ p.price.creditor ≠ p.price.debtor ∧
  b.formation = p.contract.concluded ∧ k.date.through t = true ∧ g.date.through t = true ∧
  b.deed ≠ p.price.key ∧ b.deed ≠ p.goods.key ∧ b.consideration = 0 ∧ b.limit.getD 1 ≠ 0

theorem signed_iff (w p t) :
    (attached w p = true ∧ Agreed.accepts w.deed p t = true) ↔ Signed w p t := by
  simp only [Signed,attached,Agreed.accepts,matchesPrice,basis,Papers.deed,distinct,
    date,through,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]



structure Posting where
  receipt : Item Delivery
  due : Moment
  deriving DecidableEq, Repr

abbrev Journal := List Posting

def towards (d : Moment) (xs : Journal) :=
  (xs.filter fun x => x.due == d).map Posting.receipt

def elsewhere (d : Moment) (xs : Journal) :=
  (xs.filter fun x => x.due != d).map Posting.receipt

theorem partition (b : Bond) (t d : Moment) (xs : Journal) :
    volume b t (xs.map Posting.receipt) =
      volume b t (towards d xs) + volume b t (elsewhere d xs) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases h : e.due == d <;>
      simp [towards,elsewhere,List.filter,bne,h,volume] at ih ⊢ <;> omega

def Named (p : Plan) (d : Moment) (a : Nat) : Prop :=
  (d = p.first ∧ a = p.part) ∨ (d = p.last ∧ a = p.price.units - p.part)

def Allocated (p : Plan) (t : Moment) (xs : Journal) (d : Moment) (a x y : Nat) : Prop :=
  xs.map Posting.receipt = p.paid ∧
  (∀ e ∈ xs, e.due = p.first ∨ e.due = p.last) ∧
  Received p.price t (towards d xs) x ∧ Received p.price t (elsewhere d xs) y ∧
  x ≤ a ∧ a + y ≤ p.price.units

theorem counted (p t xs d a x y) (h : Allocated p t xs d a x y) :
    Received p.price t p.paid (x + y) ∧
    p.price.units - volume p.price t p.paid = (a - x) + (p.price.units - a - y) := by
  obtain ⟨e,_,u,v,hx,hy⟩ := h
  have m := partition p.price t d xs
  rw [e,(received_iff ..).mpr u,(received_iff ..).mpr v] at m
  exact ⟨(received_iff ..).mp m,by omega⟩


def Base (p : Plan) (t : Moment) (xs : Journal) (n u : Nat) : Target → Prop
  | .price => u = p.price.units - n
  | .only d a => Named p d a ∧ ∃ x y, Allocated p t xs d a x y ∧ u = a - x

def select (p : Plan) (t : Moment) (xs : Journal) (unpaid : Nat) : Target → Option Nat
  | .price => some unpaid
  | .only d a =>
    let x := volume p.price t (towards d xs)
    let y := volume p.price t (elsewhere d xs)
    if ((d == p.first && a == p.part) || (d == p.last && a == p.price.units - p.part)) &&
       xs.map Posting.receipt == p.paid &&
       xs.all (fun e => e.due == p.first || e.due == p.last) &&
       decide (x ≤ a ∧ a + y ≤ p.price.units)
    then some (a - x) else none

theorem select_iff (p t xs n u s) :
    select p t xs (p.price.units - n) s = some u ↔ Base p t xs n u s := by
  cases s with
  | price => simp [select,Base,eq_comm]
  | only d a =>
    have rev (q : Base p t xs n u (.only d a)) :
        Named p d a ∧ xs.map Posting.receipt = p.paid ∧
        (∀ e ∈ xs, e.due = p.first ∨ e.due = p.last) ∧
        volume p.price t (towards d xs) ≤ a ∧
        a + volume p.price t (elsewhere d xs) ≤ p.price.units := by
      obtain ⟨ok,x,y,⟨m,r,v,w,k,l⟩,_⟩ := q
      rw [(received_iff ..).mpr v,(received_iff ..).mpr w]
      exact ⟨ok,m,r,k,l⟩
    simp only [select]
    split <;> rename_i h <;>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
        decide_eq_true_eq,and_assoc] at h
    · constructor
      · intro e
        exact ⟨h.1,_,_,⟨h.2.1,h.2.2.1,(received_iff ..).mp rfl,
          (received_iff ..).mp rfl,h.2.2.2⟩,(Option.some.inj e).symm⟩
      rintro ⟨_,x,y,⟨_,_,v,_⟩,rfl⟩
      rw [(received_iff ..).mpr v]
    exact iff_of_false (by intro q; contradiction) (fun q => h (rev q))

theorem within_price (p t xs n u s) (r : Received p.price t p.paid n)
    (h : Base p t xs n u s) : u ≤ p.price.units - n := by
  cases s with
  | price => exact Nat.le_of_eq h
  | only d a =>
    obtain ⟨_,x,y,g,rfl⟩ := h
    have e := (counted _ _ _ _ _ _ _ g).2
    rw [(received_iff ..).mpr r] at e
    omega

end Dogma.IncomeCap
