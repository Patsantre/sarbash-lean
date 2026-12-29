import Dogma.PropertyClosing



set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Property.Transit
open Closing (Assignment)
open Cession (Share)

def verifyAtReceipt (s : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) : Option (Option Share) :=
  if d == source a b xs && Many.distinct (keys d) && Many.distinct (events b f a) &&
      s.through f.offer.atTime && records f && assent b f.offer f.trace.receipt.time
  then paid b f a else none

def GivenInTime (s : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) (p : Option Share) :=
  d = source a b xs ∧ Many.Distinct (keys d) ∧ Many.Distinct (events b f a) ∧
    s.through f.offer.atTime=true ∧ records f=true ∧
    Mutual b f.offer f.trace.receipt.time ∧ Handover b f a p

theorem verifyAtReceipt_iff (s b f a d xs p) :
    verifyAtReceipt s b f a d xs=some p ↔ GivenInTime s b f a d xs p := by
  unfold verifyAtReceipt GivenInTime
  split
  next e =>
    simp only [Bool.and_eq_true,Many.distinct_iff,beq_iff_eq,mutual_iff] at e
    obtain ⟨⟨⟨⟨⟨eq,j⟩,k⟩,w⟩,r⟩,m⟩ := e
    rw [paid_iff _ _ _ _ r m]
    exact ⟨fun l => ⟨eq,j,k,w,r,m,l⟩,fun h => h.2.2.2.2.2.2⟩
  next e =>
    simp only [Bool.and_eq_true,Many.distinct_iff,beq_iff_eq,mutual_iff,and_assoc] at e
    exact ⟨by simp,fun h => False.elim (e ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1,h.2.2.2.2.2.1⟩)⟩

def record (s : Moment) (b : Bond) (f : File) (a : Option Assignment)
    (d : Book) (xs : List Bond) (t : Moment) : Option Decision :=
  if s.through t then do
    let p ← verifyAtReceipt s b f a d xs
    if f.trace.receipt.time.through t then
      some ⟨some f.trace.receipt.time,⟨xs,p.map Share.acquired⟩⟩
    else some ⟨none,d⟩
  else none

theorem record_iff (s b f a d xs t z) :
    record s b f a d xs t=some z ↔ s.through t=true ∧
      (∃ p, GivenInTime s b f a d xs p) ∧
      (if f.trace.receipt.time.through t then
        Decision.mk (some f.trace.receipt.time) (restOf a b xs) else ⟨none,d⟩)=z := by
  simp only [←verifyAtReceipt_iff]
  unfold record
  cases s.through t <;> simp only [Bool.false_eq_true,false_and,if_false,if_true,true_and]
  cases h : verifyAtReceipt s b f a d xs with
  | none => simp
  | some p =>
    have u := unchanged ((verifyAtReceipt_iff ..).mp h).2.2.2.2.2.2 xs
    cases f.trace.receipt.time.through t <;> simp [u]

theorem former (s b f a d xs t) :
    post s b f a d xs t =
      if f.offer.atTime.through f.trace.dispatched.time then record s b f a d xs t else none := by
  cases o : f.offer.atTime.through f.trace.dispatched.time <;>
    simp [post,record,verify,verifyAtReceipt,o]

theorem difference (s b f a d xs t) :
    post s b f a d xs t ≠ record s b f a d xs t ↔
    f.offer.atTime.through f.trace.dispatched.time=false ∧
    s.through t=true ∧ ∃ p, GivenInTime s b f a d xs p := by
  have live : record s b f a d xs t ≠ none ↔
      s.through t=true ∧ ∃ p, GivenInTime s b f a d xs p := by
    constructor
    · intro n
      cases e : record s b f a d xs t with
      | none => contradiction
      | some z =>
        obtain ⟨h,p,_⟩ := (record_iff ..).mp e
        exact ⟨h,p⟩
    · rintro ⟨h,p⟩ e
      have q := (record_iff s b f a d xs t _).mpr ⟨h,p,rfl⟩
      rw [e] at q
      contradiction
  rw [former,←live]
  cases f.offer.atTime.through f.trace.dispatched.time <;> simp [ne_comm]

theorem timing {s b f a d xs t z} (h : record s b f a d xs t=some z) :
    f.offer.atTime.through f.trace.receipt.time=true ∧
    f.trace.dispatched.time.through f.trace.receipt.time=true ∧
    (z.concluded=some f.trace.receipt.time ↔ f.trace.receipt.time.through t=true) ∧
    (z.concluded=none ↔ f.trace.receipt.time.through t=false) ∧
    (z.concluded=none → z.book=d) := by
  obtain ⟨_,⟨p,_,_,_,_,r,m,_⟩,rfl⟩ := (record_iff ..).mp h
  simp only [records,matchesReceipt,Bool.and_eq_true] at r
  refine ⟨m.2.2.2.2.2.1,r.2.2,?_⟩
  cases f.trace.receipt.time.through t <;> simp

theorem noNew {s b f a d xs t z} (ok : record s b f a d xs t=some z)
    (spent : f.trace.receipt.time.through t=true) :
    keys d=b.key::keys z.book ∧ b.key ∉ keys z.book ∧ Many.Distinct (keys z.book) ∧
      z.book.debts=xs ∧ z.book.asset=(restOf a b xs).asset := by
  obtain ⟨_,⟨p,hd,j,_⟩,rfl⟩ := (record_iff ..).mp ok
  rw [if_pos spent]
  have e : keys d=b.key::keys (restOf a b xs) := by rw [hd]; cases a <;> rfl
  rw [e] at j
  cases j with
  | cons h tail => exact ⟨e,h,tail,rfl,rfl⟩

theorem noReplay {s b f a d xs t z} (ok : record s b f a d xs t=some z)
    (spent : f.trace.receipt.time.through t=true)
    (s' : Moment) (c : Bond) (same : c.key=b.key) (u : File)
    (g : Option Assignment) (ys : List Bond) (v : Moment) :
    record s' c u g z.book ys v=none ∧ post s' c u g z.book ys v=none := by
  rw [former]
  cases h : record s' c u g z.book ys v with
  | none => simp
  | some w =>
    obtain ⟨_,⟨_,hd,_⟩,_⟩ := (record_iff ..).mp h
    apply False.elim
    apply (noNew ok spent).2.1
    rw [hd,←same]
    simp [keys,source]

end Dogma.Substitute.Receipt.Property.Transit
