import Dogma.FilingPresentationControl



set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation.Series
open Alternative Time Demand

def keys (b : Tender) : List Key := b.offer.uid :: EventKeys.opt b.acceptance
def used (f : File) (xs : List Tender) :=
  identifiers f.i.h ++ EventKeys.opt f.statement ++ xs.bind keys

def real (f : File) (b : Tender) :=
  order f b && Instalments.admissible (schedule f) b.offer &&
    took f.i.a f.i.z f.i.t b

theorem real_iff (f b) : real f b=true ↔ Countable f b ∧ Taken f b := by
  rw [real,Bool.and_eq_true,Bool.and_eq_true,order_iff,Instalments.admissible_iff,took_iff]
  rfl

def precedes (u : Tender) (t : Moment) :=
  u.acceptance.any (fun e => e.time.earlier t)

def Before (u : Tender) (t : Moment) :=
  ∃ e, u.acceptance=some e ∧ e.time.earlier t=true

theorem before_iff (u t) : precedes u t=true ↔ Before u t := by
  cases h : u.acceptance <;> simp [precedes,Before,h,Option.any]

def size (u : Tender) := u.offer.what.units

def paid : List Tender → Nat
  | [] => 0
  | b::bs => size b + paid bs


def past (f : File) (s : Step) : List Tender → Tender → Bool
  | [], q => q.start == s
  | b::bs, q =>
    b.start == s && real f b && precedes b ((bs.headD q).offer.time) && past f s bs q

inductive Settled (f : File) (s : Step) : List Tender → Tender → Prop where
  | now {q} : q.start=s → Settled f s [] q
  | more {b bs q} : b.start=s → Countable f b → Taken f b →
      Before b ((bs.headD q).offer.time) → Settled f s bs q → Settled f s (b::bs) q

theorem past_iff (f s xs q) : past f s xs q=true ↔ Settled f s xs q := by
  constructor
  · induction xs with
    | nil => intro h; exact .now ((beq_iff_eq ..).mp h)
    | cons b bs ih =>
      simp only [past,Bool.and_eq_true,beq_iff_eq,real_iff,before_iff]
      rintro ⟨⟨⟨a,c,k⟩,e⟩,y⟩
      exact .more a c k e (ih y)
  · intro h
    induction h with
    | now k => simp [past,k]
    | more a c k e _ ih => simp [past,a,real_iff,c,k,before_iff,e,ih]

theorem each {f s xs q} (h : Settled f s xs q) :
    q.start=s ∧ ∀ b ∈ xs, b.start=s ∧ Countable f b ∧ Taken f b ∧ 0<size b := by
  induction h with
  | now k => exact ⟨k,by simp⟩
  | @more b bs q a c k e _ ih =>
    refine ⟨ih.1,?_⟩
    intro u j
    rcases List.mem_cons.mp j with rfl|m
    · refine ⟨a,c,k,?_⟩
      rcases c.2 with w|w <;> exact w.1.2.2.2
    exact ih.2 u m

def fitsBook (f : File) (s : Step) (xs : List Tender) (q : Tender) :=
  first f && (f.i.h.tender == some (xs.headD q)) &&
    EventKeys.distinct (used f ((xs++[q]).drop 1)) &&
    past f s xs q && order f q && Instalments.admissible (schedule f) q.offer &&
    decide (paid xs + size q ≤ f.i.z.backup.units)

def Book (f : File) (s : Step) (xs : List Tender) (q : Tender) :=
  Found f ∧ f.i.h.tender=some (xs.headD q) ∧ EventKeys.Unique (used f ((xs++[q]).drop 1)) ∧
    Settled f s xs q ∧ Countable f q ∧ paid xs + size q ≤ f.i.z.backup.units

theorem book_iff (f s xs q) : fitsBook f s xs q=true ↔ Book f s xs q := by
  simp only [fitsBook,Book,Bool.and_eq_true,first_iff,beq_iff_eq,EventKeys.distinct_iff,
    past_iff,Countable,order_iff,Instalments.admissible_iff,decide_eq_true_eq,and_assoc]
  rfl

theorem nonempty {f s xs q} (h : Book f s xs q) :
    0 < size q ∧ paid xs < f.i.z.backup.units ∧ q.start=s := by
  obtain ⟨_,_,_,k,c,e⟩ := h
  have pos : 0<size q := by rcases c.2 with w|w <;> exact w.1.2.2.2
  exact ⟨pos,by omega,(each k).1⟩

end Dogma.Optional.Filing.Nominal.Presentation.Series
