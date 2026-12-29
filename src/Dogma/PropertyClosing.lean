import Dogma.PropertyReceipt

set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Property
open Closing (Assignment)
open Cession (Right Share)



structure Decision where
  concluded : Option Moment
  book : Book
  deriving Repr, DecidableEq

def post (s : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) (t : Moment) : Option Decision :=
  if s.through t then do
    let p ← verify s b f a d xs
    if f.trace.receipt.time.through t then
      some ⟨some f.trace.receipt.time,⟨xs,p.map Share.acquired⟩⟩
    else some ⟨none,d⟩
  else none

def restOf (a : Option Assignment) (b : Bond) (xs : List Bond) : Book :=
  ⟨xs,a.map (fun x => {x.right with b:={x.right.b with creditor:=b.creditor}})⟩

theorem unchanged {b f a p} (h : Handover b f a p) (xs) :
    Book.mk xs (p.map Share.acquired) = restOf a b xs := by
  cases a with
  | none => cases p with
    | none => rfl
    | some _ => cases h
  | some x => cases p with
    | none => cases h
    | some y => simp [restOf,(credit h).2.2.2.1]

theorem post_iff (s b f a d xs t z) :
    post s b f a d xs t=some z ↔ s.through t=true ∧
      (∃ p, Established s b f a d xs p) ∧
      (if f.trace.receipt.time.through t then
        Decision.mk (some f.trace.receipt.time) (restOf a b xs) else ⟨none,d⟩)=z := by
  simp only [←verify_iff]
  unfold post
  cases s.through t <;> simp only [Bool.false_eq_true,false_and,if_false,if_true,true_and]
  cases h : verify s b f a d xs with
  | none => simp
  | some p =>
    have u := unchanged ((verify_iff ..).mp h).2.2.2.2.2.2.2 xs
    cases f.trace.receipt.time.through t <;> simp [u]

theorem whenClosed {s b f a d xs t z} (ok : post s b f a d xs t=some z) :
    (z.concluded=some f.trace.receipt.time ↔ f.trace.receipt.time.through t=true) ∧
    (z.concluded=none ↔ f.trace.receipt.time.through t=false) ∧
    (z.concluded=none → z.book=d) := by
  obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
  cases f.trace.receipt.time.through t <;> simp

theorem chronology {s b f a d xs t z} (ok : post s b f a d xs t=some z) :
    s.through f.offer.atTime=true ∧ f.offer.atTime.through f.trace.dispatched.time=true ∧
    f.trace.dispatched.time.through f.trace.receipt.time=true ∧
    f.trace.receipt.what.giver=b.debtor ∧ f.trace.receipt.what.recipient=b.creditor ∧
    f.trace.receipt.what.forKey=b.key ∧ f.trace.receipt.deal=b.deal ∧
    f.trace.receipt.what.object=f.offer.asset ∧ f.trace.receipt.what.units=f.offer.count := by
  obtain ⟨_,⟨p,_,_,_,initial,sent,r,_,u⟩,_⟩ := (post_iff ..).mp ok
  simp only [records,matchesReceipt,Bool.and_eq_true] at r
  refine ⟨initial,sent,r.2.2,?_⟩
  cases a with
  | none => cases p with
    | some _ => cases u
    | none =>
      obtain ⟨_,_,e,k,g,i,_,v,_,n,_⟩ := u
      exact ⟨g,i,k,e,v,n⟩
  | some x => cases p with
    | none => cases u
    | some y =>
      obtain ⟨⟨_,_,_,_,_,_,_,_,_,e,k,g,i,v,n⟩,_⟩ := u
      exact ⟨g,i,k,e,v,n⟩

theorem noNew {s b f a d xs t z} (ok : post s b f a d xs t=some z)
    (spent : f.trace.receipt.time.through t=true) :
    keys d=b.key::keys z.book ∧ b.key ∉ keys z.book ∧ Many.Distinct (keys z.book) ∧
      z.book.debts=xs ∧ z.book.asset=(restOf a b xs).asset := by
  obtain ⟨_,⟨p,hd,j,_⟩,rfl⟩ := (post_iff ..).mp ok
  rw [if_pos spent]
  have e : keys d=b.key::keys (restOf a b xs) := by rw [hd]; cases a <;> rfl
  rw [e] at j
  cases j with
  | cons h tail => exact ⟨e,h,tail,rfl,rfl⟩



theorem noReplay {s b f a d xs t z} (ok : post s b f a d xs t=some z)
    (spent : f.trace.receipt.time.through t=true)
    (s' : Moment) (c : Bond) (same : c.key=b.key) (u : File)
    (g : Option Assignment) (ys : List Bond) (v : Moment) :
    post s' c u g z.book ys v=none := by
  cases h : post s' c u g z.book ys v with
  | none => rfl
  | some w =>
    obtain ⟨_,⟨_,hd,_⟩,_⟩ := (post_iff ..).mp h
    apply False.elim
    apply (noNew ok spent).2.1
    rw [hd,←same]
    simp [keys,source]

end Dogma.Substitute.Receipt.Property
