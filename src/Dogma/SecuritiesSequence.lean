import Dogma.SecuritiesPerformanceBooks
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.SecuritiesPerformance.Sequence
open Cession (Right)
open SecurityInKind




def available (f : Case) (u : Lot) :=
  f.prior.filter (fun e => e.time.earlier u.act.raw.delivery.time)

def before (f : Case) (t : Moment) (u : Lot) := volume f.original.b t (available f u)
def total (f : Case) (t : Moment) := volume f.original.b t f.prior

def order (f : Case) (t : Moment) (us : List Lot) :=
  decide (us ≠ []) && Personal.Promise.Natural.proper f.file t f.prior &&
  f.prior.all (fun e => us.all fun u =>
    e.time.earlier u.act.raw.delivery.time || u.act.move.date.earlier e.time) &&
  Trace.ordered (us.map Lot.record) && Trace.ordered (chronicle (us.map Lot.act)) &&
  Many.distinct (f.numbers us)

def Order (f : Case) (t : Moment) (us : List Lot) :=
  us ≠ [] ∧ Personal.Promise.Natural.History f.file t f.prior ∧
  (∀ e ∈ f.prior, ∀ u ∈ us, e.time.earlier u.act.raw.delivery.time=true ∨
    u.act.move.date.earlier e.time=true) ∧
  Trace.Admissible (us.map Lot.record) ∧ Trace.Admissible (chronicle (us.map Lot.act)) ∧
  Many.Distinct (f.numbers us)

theorem order_iff (f t us) : order f t us=true ↔ Order f t us := by
  simp only [order,Order,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,
    Personal.Promise.Natural.history_iff,List.all_eq_true,Trace.ordered_iff,Many.distinct_iff,and_assoc]

theorem available_iff (f u e) :
    e∈available f u ↔ e∈f.prior ∧
    (e.time.day<u.act.raw.delivery.time.day ∨
      e.time.day=u.act.raw.delivery.time.day ∧ e.time.pos<u.act.raw.delivery.time.pos) := by
  simp only [available,List.mem_filter,Moment.before_iff]

theorem recordBefore (f u t n) : before f t u=n ↔ Dogma.Received f.original.b t (available f u) n :=
  Dogma.received_iff ..

theorem recordTotal (f t n) : total f t=n ↔ Dogma.Received f.original.b t f.prior n :=
  Dogma.received_iff ..

def walk (f : Case) (t : Moment) (used : Nat) : List Lot → Option Book
  | [] =>
    if used ≤ f.cover.cap ∧ total f t + used ≤ f.original.b.units
    then some ⟨initial f (total f t + used),f.cover.cap-used,[]⟩ else none
  | u::us => do
    let z ← step f t (initial f (before f t u+used)) used u
    let b ← walk f t (used+z.share.acquired.b.units) us
    return put z b

inductive Course (f : Case) (t : Moment) : Nat → List Lot → Book → Prop
  | done {n used room} (paid : Received f.original.b t f.prior n)
      (limit : used+room=f.cover.cap) (funds : n+used≤f.original.b.units) :
      Course f t used [] ⟨initial f (n+used),room,[]⟩
  | add {n used u z us b} (paid : Received f.original.b t (available f u) n)
      (first : Due f t (initial f (n+used)) used u z)
      (tail : Course f t (used+u.record.what.units) us b) :
      Course f t used (u::us) (put z b)

theorem walk_iff (f t used us b) : walk f t used us=some b ↔ Course f t used us b := by
  constructor
  · induction us generalizing used b with
    | nil =>
      rw [walk]
      split
      · next k =>
        intro h; cases h
        exact .done ((recordTotal ..).mp rfl) (by omega) k.2
      intro h; contradiction
    | cons u us ih =>
      rw [walk]
      intro h
      obtain ⟨z,p,q⟩ := Option.bind_eq_some.mp h
      obtain ⟨v,g,e⟩ := Option.bind_eq_some.mp q
      have good := (step_iff ..).mp p
      rw [good.recorded] at g
      cases Option.some.inj e
      exact .add ((recordBefore ..).mp rfl) good (ih _ _ g)
  · intro k
    induction k with
    | done paid lim funds =>
      rw [walk,(recordTotal ..).mpr paid,if_pos ⟨by omega,funds⟩]
      congr 2; omega
    | add paid first _ ih =>
      rw [walk,(recordBefore ..).mpr paid,(step_iff ..).mpr first]
      simp only [bind, Option.bind, first.recorded, ih, Option.pure_def]

def read (f : Case) (t : Moment) (us : List Lot) :=
  if order f t us then walk f t 0 us else none

theorem read_iff (f t us b) :
    read f t us=some b ↔ Order f t us ∧ Course f t 0 us b := by
  unfold read
  split
  · next k => simp [(order_iff ..).mp k,walk_iff]
  next k => simp [mt (order_iff ..).mpr k]

end Dogma.SecuritiesPerformance.Sequence
