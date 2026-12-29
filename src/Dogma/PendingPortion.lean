import Dogma.FilingSeriesDecision





set_option autoImplicit false
namespace Dogma.PendingPortion

open Optional Optional.Time Optional.Demand Optional.Filing
open Optional.Filing.Nominal.Presentation
open Series (size)

abbrev face (f : File) := f.i.z.backup.units




structure PairOK (f : File) (b q : Tender) : Prop where
  found : Found f
  head : f.i.h.tender = some b
  unique : EventKeys.Unique (Series.used f [q])
  same : q.start = b.start
  earlier : b.offer.time.earlier q.offer.time = true
  left : Countable f b
  right : Countable f q
  limit : size b + size q ≤ face f

def offerOK (f : File) (b : Tender) :=
  order f b && Instalments.admissible (schedule f) b.offer

theorem offerOK_iff (f b) : offerOK f b = true ↔ Countable f b := by
  rw [offerOK, Bool.and_eq_true, order_iff, Instalments.admissible_iff]
  rfl

def fits (f : File) (b q : Tender) :=
  first f && f.i.h.tender == some b && EventKeys.distinct (Series.used f [q]) &&
    q.start == b.start && b.offer.time.earlier q.offer.time &&
    offerOK f b && offerOK f q && decide (size b + size q ≤ face f)

theorem fits_iff (f b q) : fits f b q = true ↔ PairOK f b q := by
  simp only [fits, Bool.and_eq_true, first_iff, beq_iff_eq, EventKeys.distinct_iff,
    offerOK_iff, decide_eq_true_eq, and_assoc]
  exact ⟨fun ⟨a,h,k,s,e,l,r,n⟩ => ⟨a,h,k,s,e,l,r,n⟩,
    fun p => ⟨p.found,p.head,p.unique,p.same,p.earlier,p.left,p.right,p.limit⟩⟩

theorem PairOK.parts {f b q} (p : PairOK f b q) :
    0 < size b ∧ size b < face f ∧ 0 < size q ∧ size q < face f := by
  have l : 0 < size b := (Filing.quantity f b p.left).2.1
  have r : 0 < size q := (Filing.quantity f q p.right).2.1
  have k := p.limit
  omega

theorem PairOK.parties {f b q} (p : PairOK f b q) :
    Nominal.Presentation.holder f.i.x f.i.z = some b.start.what.actor ∧
    b.start.what.actor = f.i.a.d ∧ b.start.what.actor ≠ f.i.a.k ∧
    b.start.what.to = f.i.a.k ∧ menu f.i.t f.i.x f.i.z.backup = some false ∧
    ∀ t ∈ [b,q], t.start = b.start ∧ t.offer.what.giver = f.i.a.d ∧
      t.offer.what.recipient = f.i.a.k ∧ t.offer.what.object = f.i.z.backup.object := by
  obtain ⟨ev,st⟩ := (optional_iff ..).mp p.found.1.1
  have d := p.left.1.1.2.2.1
  have a := (Nominal.Presentation.holder_iff ..).mpr ⟨ev,st,d⟩
  obtain ⟨_,ne,m⟩ := exclusive a f.i.t
  refine ⟨a,d,ne,p.left.1.1.2.2.2.1,m,?_⟩
  intro t ht
  have r : t.start = b.start ∧ Countable f t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨rfl,p.left⟩
    · exact ⟨p.same,p.right⟩
  have g := (Filing.quantity f t r.2).1.2.2.1
  exact ⟨r.1,g.1.symm,g.2.1.symm,g.2.2.2.1.symm⟩

private theorem apart {xs ys : List Key} (p : EventKeys.Unique (xs ++ ys)) :
    EventKeys.Unique ys ∧ ∀ k ∈ ys, k ∉ xs := by
  induction xs with
  | nil => exact ⟨p,by simp⟩
  | cons x xs ih =>
    cases p with
    | add h tail =>
      obtain ⟨t,i⟩ := ih tail
      refine ⟨t,fun k m a => ?_⟩
      rcases List.mem_cons.mp a with rfl | n
      · exact h (Joint.append.mpr (.inr m))
      · exact i k m n



theorem PairOK.fresh {f b q} (p : PairOK f b q) :
    EventKeys.Unique (Series.keys q) ∧ ∀ k ∈ Series.keys q,
      k ∉ identifiers f.i.h ++ EventKeys.opt f.statement := by
  apply apart
  simpa [Series.used, List.bind] using p.unique

theorem PairOK.different {f b q} (p : PairOK f b q) : q.offer.uid ≠ b.offer.uid := by
  intro e
  have h := p.fresh.2 q.offer.uid (by simp [Series.keys])
  apply h
  exact Joint.append.mpr (.inl (by simp [identifiers,p.head,e,Joint.append]))


inductive Turn where | receiptFirst | offerFirst
  deriving Repr, DecidableEq

def Coincides (b q : Tender) :=
  ∃ e, b.acceptance = some e ∧ e.time = q.offer.time

def Prior (o : Turn) (f : File) (b q : Tender) :=
  Taken f b ∧ (Series.Before b q.offer.time ∨ o = .receiptFirst ∧ Coincides b q)

def prior (o : Turn) (f : File) (b q : Tender) :=
  took f.i.a f.i.z f.i.t b && (Series.precedes b q.offer.time ||
    (o == .receiptFirst && b.acceptance.any (fun e => e.time == q.offer.time)))

theorem prior_iff (o f b q) : prior o f b q = true ↔ Prior o f b q := by
  have tie : b.acceptance.any (fun e => e.time == q.offer.time) = true ↔ Coincides b q := by
    cases h : b.acceptance <;> simp [Coincides,h,Option.any]
  simp only [prior,Prior,Bool.and_eq_true,Bool.or_eq_true,took_iff,
    Series.before_iff,beq_iff_eq,tie]



def previous (o : Turn) (f : File) (b q : Tender) : List Tender :=
  if prior o f b q then [b] else []

def total (f : File) (b q : Tender) : Option Account :=
  if took f.i.a f.i.z f.i.t b then Series.posting f [b] q
  else if b.acceptance.isNone then Series.posting f [] q else none

structure Report where
  chooser : Person
  firstDuty : Verdict
  firstTaken : Bool
  atOffer : Account
  secondDuty : Verdict
  secondTaken : Bool
  balance : Option Account
  deriving Repr, DecidableEq

def Report.line (y : Report) : Series.Line :=
  ⟨y.atOffer.credited,y.secondDuty,y.secondTaken,y.balance⟩

def report (o : Turn) (u : Series.Unit) (r : Rule) (f : File) (b q : Tender) : Report :=
  let xs := previous o f b q
  ⟨f.i.z.authorized, Filing.due r f, took f.i.a f.i.z f.i.t b,
   settle (face f) (Series.paid xs),
   (right r f.i b.start).restrict (Series.allows u f xs q),
   took f.i.a f.i.z f.i.t q, total f b q⟩



def read (o : Turn) (u : Series.Unit) (r : Rule) (f : File) (q : Tender) : Option Report :=
  f.i.h.tender.bind fun b => if fits f b q then some (report o u r f b q) else none

theorem read_eq (o u r f b q y) (h : f.i.h.tender = some b) :
    read o u r f q = some y ↔ PairOK f b q ∧ report o u r f b q = y := by
  simp only [read,h,Option.bind,← fits_iff]
  split <;> simp_all

theorem PairOK.run {f b q} (p : PairOK f b q) (o u r) :
    read o u r f q = some (report o u r f b q) :=
  (read_eq _ _ _ _ _ _ _ p.head).mpr ⟨p,rfl⟩

theorem available (o u r f q) :
    (∃ y, read o u r f q = some y) ↔ ∃ b, PairOK f b q := by
  constructor
  · rintro ⟨y,h⟩
    cases k : f.i.h.tender with
    | none => simp [read,k] at h
    | some b => exact ⟨b,((read_eq _ _ _ _ _ _ _ k).mp h).1⟩
  · rintro ⟨b,p⟩
    exact ⟨_,p.run o u r⟩

end Dogma.PendingPortion
