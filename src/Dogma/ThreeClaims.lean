import Dogma.Overlapping
import Dogma.EventKeys


set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Overdue.Overlap
open Injury.Selection (Event)
structure Triple where
  interest : Nat
  penalty : Nat
  damage : Nat
  deriving DecidableEq, Repr
def Triple.total (z : Triple) := z.interest+z.penalty+z.damage
def Triple.report (z : Triple) := [z.interest,z.penalty,z.damage,z.total]
def base (r : Rule) (i p l : Nat) : Option Triple :=
  match r with
  | .interest => some ⟨i,0,l-i⟩
  | .penalty => some ⟨0,p,l-p⟩
  | .both => some ⟨i,p,l-i-p⟩
  | _ => none
theorem gross (r i p l z) (h : base r i p l=some z) :
    z.total=max (z.interest+z.penalty) l ∧ z.damage=l-(z.interest+z.penalty) ∧
    z.interest=(if r=.penalty then 0 else i) ∧ z.penalty=(if r=.interest then 0 else p) := by
  cases r <;> simp [base] at h <;> subst z <;> simp [Triple.total] <;> omega

def balance (d x : Triple) : Triple :=
  let pool := d.total-x.total
  let a := min pool (d.interest-x.interest)
  let b := min (pool-a) (d.penalty-x.penalty)
  ⟨a,b,pool-a-b⟩
theorem conserved (d x) :
    (balance d x).total=d.total-x.total ∧
    (balance d x).interest≤d.interest-x.interest ∧
    (balance d x).penalty≤d.penalty-x.penalty ∧
    (balance d x).damage≤d.damage-x.damage := by
  simp [balance,Triple.total]; omega

theorem unique (d x z : Triple) :
    balance d x=z ↔
      z.total=d.total-x.total ∧
      z.interest=min z.total (d.interest-x.interest) ∧
      z.penalty=min (z.total-z.interest) (d.penalty-x.penalty) := by
  constructor
  · rintro rfl
    rw [(conserved d x).1]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨h,a,b⟩
  cases z
  simp only [Triple.total] at h a b
  simp only [balance,Triple.total,Triple.mk.injEq]
  omega

structure Keys where
  interest : Key
  penalty : Key
  loss : Key
  deriving DecidableEq, Repr
def sound (t : Event) (k : Keys) :=
  k.interest != k.penalty && k.interest != k.loss && k.penalty != k.loss &&
  t.obligation.key != k.interest && t.obligation.key != k.penalty && t.obligation.key != k.loss &&
  Foreign.money t.obligation.object && t.obligation.debtor != t.obligation.creditor &&
  t.obligation.conduct==Mode.doAct && t.kind==Redress.Breach.missing
def liability (t : Event) (k : Key) :=
  {t.obligation with key:=k,source:=t.obligation.key}
structure Receipt where
  event : Event
  transfer : Delivery
  known : Moment
  deriving DecidableEq, Repr
def atTime (t : Event) (s : Moment) (e : Item Receipt) :=
  t==e.what.event && t.stamp.earlier e.time && e.time.through e.what.known &&
    e.what.known.through s
def seen (t : Event) (s : Moment) (es : List (Item Receipt)) : List (Item Delivery) :=
  (es.filter (atTime t s)).map fun e => ⟨e.uid,e.deal,e.time,e.what.transfer⟩
def credits (t : Event) (k : Keys) (c s : Moment) (es : List (Item Receipt)) : Triple :=
  let read := fun a => volume (liability t a) c (seen t s es)
  ⟨read k.interest, read k.penalty,read k.loss⟩
def recognized (d x : Triple) : Triple :=
  ⟨if d.interest=0 then 0 else x.interest, if d.penalty=0 then 0 else x.penalty,
   if d.damage=0 then 0 else x.damage⟩

inductive PaymentUse where | earmarked | common deriving DecidableEq, Repr
def applyCash (v : PaymentUse) (d x : Triple) :=
  match v with
  | .common => balance d (recognized d x)
  | .earmarked => Triple.mk (d.interest-x.interest) (d.penalty-x.penalty) (d.damage-x.damage)

theorem amounts (d x) :
    (applyCash .common d x).total = d.total - (recognized d x).total ∧
    (applyCash .earmarked d x).total = d.total -
       (min d.interest x.interest + min d.penalty x.penalty + min d.damage x.damage) := by
  refine ⟨(conserved ..).1,?_⟩
  simp [applyCash,Triple.total]
  omega

theorem noInterest (v) (d x : Triple) (n) (h : d.interest = 0) :
    applyCash v d {x with interest:=n} = applyCash v d x := by
  cases v <;> simp [applyCash,recognized,h]
theorem noPenalty (v) (d x : Triple) (n) (h : d.penalty = 0) :
    applyCash v d {x with penalty:=n} = applyCash v d x := by
  cases v <;> simp [applyCash,recognized,h]

def final (t : Event) (k : Keys) (c s : Moment) (es : List (Item Receipt))
    (r : Rule) (i p l : Nat) (use : PaymentUse := .common) :=
  if sound t k && Trace.ordered es && t.stamp.through c && c.through s then
    (base r i p l).map fun d => applyCash use d (credits t k c s es)
  else none

theorem included (t s es a) : a ∈ seen t s es ↔
    ∃ e ∈ es, t=e.what.event ∧ t.stamp.earlier e.time=true ∧ e.time.through e.what.known=true ∧
      e.what.known.through s=true ∧ Item.mk e.uid e.deal e.time e.what.transfer=a := by
  simp [seen,List.mem_map,List.mem_filter,atTime,and_assoc]
theorem distinct (t k a) (h : sound t k=true) :
    ¬(Qualifies (liability t k.interest) a ∧ Qualifies (liability t k.penalty) a) ∧
    ¬(Qualifies (liability t k.interest) a ∧ Qualifies (liability t k.loss) a) ∧
    ¬(Qualifies (liability t k.penalty) a ∧ Qualifies (liability t k.loss) a) := by
  simp only [sound,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e,f⟩,g⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨fun ⟨x,y⟩ => e (x.2.1.symm.trans y.2.1),fun ⟨x,y⟩ => f (x.2.1.symm.trans y.2.1),
    fun ⟨x,y⟩ => g (x.2.1.symm.trans y.2.1)⟩
theorem settled (t k c s es r i p l use v) :
    final t k c s es r i p l use=some v ↔ sound t k=true ∧ Trace.Admissible es ∧
      t.stamp.through c=true ∧ c.through s=true ∧
      ∃ d, base r i p l=some d ∧ ∃ a b h,
        Received (liability t k.interest) c (seen t s es) a ∧
        Received (liability t k.penalty) c (seen t s es) b ∧
        Received (liability t k.loss) c (seen t s es) h ∧ applyCash use d ⟨a,b,h⟩=v := by
  rw [final,Defects.if_result]
  simp only [Option.map_eq_some',credits,← received_iff,Bool.and_eq_true,and_assoc,
    Trace.ordered_iff]
  simp

def combined (book : Book) (t : Event) (k : Keys) (c s : Moment)
    (es : List (Item Receipt)) (r : Rule) (i p l : Nat) (use : PaymentUse) :=
  if book.reason.debt==t.obligation && Trace.ordered book.payments &&
      EventKeys.disjoint book.payments es then final t k c s es r i p l use else none

theorem combined_iff (book t k c s es r i p l use z) :
    combined book t k c s es r i p l use = some z ↔
      book.reason.debt = t.obligation ∧ Trace.Admissible book.payments ∧
      (∀ q ∈ book.payments, ∀ x ∈ es, q.uid ≠ x.uid) ∧
      final t k c s es r i p l use = some z := by
  rw [combined,Defects.if_result]
  simp [Trace.ordered_iff,EventKeys.disjoint_iff,and_assoc]

theorem noReuse (book t k c s es r i p l use z) (a b)
    (h : combined book t k c s es r i p l use = some z) (m : a ∈ book.payments) (n : b ∈ es) :
    a.uid ≠ b.uid :=
  ((combined_iff ..).mp h).2.2.1 a m b n



def atStart (b : Book) (m : Moment) :=
  b.reason.debt.units-volume b.reason.debt m b.payments
def outstanding (b : Book) (m : Moment) (burden : Nat → Evidence) : Interest.Schedule :=
  fun d => (capital .quotation b burden d).map fun z =>
    if d=m.day then min z (atStart b m) else z

structure Rates where
  forum : Forum
  table : List Publication
  special : Option Special := none
  deriving Repr, DecidableEq
def ratesAt (b : Book) (s : Moment) (r : Rates) :=
  selection b.reason.debt s.day r.special (published b.reason.debt r.forum .book s.day r.table)

def interestFor (r : Rule) (b : Book) (m : Moment) (last : Nat) (s : Moment)
    (burden : Nat → Evidence) (rates : Rates) (days : Nat) (year : Nat → Nat) :=
  if r=.penalty then some 0 else
    price (outstanding b m burden) (ratesAt b s rates) m.day (last+1-m.day) days year

def fromBook (b : Book) (t : Event) (k : Keys) (c s : Moment)
    (es : List (Item Receipt)) (r : Rule) (p l : Nat) (use : PaymentUse)
    (burden : Nat → Evidence) (rates : Rates) (days : Nat) (year : Nat → Nat) := do
  let first ← begins .presumed b.reason
  if first != t.stamp.day || c.day < first || b.complete < c.day || atStart b t.stamp == 0 then none else
  let i ← interestFor r b t.stamp c.day s burden rates days year
  combined b t k c s es r i p l use

theorem fromBook_iff (b t k c s es r p l use burden rates days year z) :
    fromBook b t k c s es r p l use burden rates days year = some z ↔
    ∃ first, begins .presumed b.reason = some first ∧ first = t.stamp.day ∧ first ≤ c.day ∧
      c.day ≤ b.complete ∧ 0 < atStart b t.stamp ∧
      ∃ i, interestFor r b t.stamp c.day s burden rates days year = some i ∧
        combined b t k c s es r i p l use = some z := by
  simp only [fromBook,bind,Option.bind_eq_some]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  split
  · next bad =>
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at bad
    constructor
    · intro no; cases no
    · rintro ⟨a,g,f,q,_⟩; omega
  · next good =>
    rw [Option.bind_eq_some]
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at good
    constructor
    · intro e; exact ⟨by omega,by omega,by omega,by omega,e⟩
    · exact fun h => h.2.2.2.2

theorem noUnusedRate (b t k c s es p l use burden r r' d d' y y') :
    fromBook b t k c s es .penalty p l use burden r d y =
    fromBook b t k c s es .penalty p l use burden r' d' y' := by
  simp only [fromBook,interestFor,if_true]

theorem principalOutstanding (b t k c s es r p l use burden rates days year z)
    (h : fromBook b t k c s es r p l use burden rates days year=some z) :
    volume t.obligation t.stamp b.payments < t.obligation.units := by
  obtain ⟨_,_,_,_,_,amt,_,_,sub⟩ := (fromBook_iff ..).mp h
  have link := ((combined_iff ..).mp sub).1
  rw [←link]
  unfold atStart at amt
  omega

end Dogma.Overdue.Overlap
