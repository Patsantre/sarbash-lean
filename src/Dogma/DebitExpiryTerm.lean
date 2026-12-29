import Dogma.DebitExpiry





set_option autoImplicit false

namespace Dogma.DebitExpiry
open Secondary Secondary.Means Secondary.Means.Instant
open Secondary.Means.Instant.Presentation

structure Grant where
  number : Key

  issued : Order
  expires : Option Moment := none
  revoked : Option Moment := none
  deriving Repr, DecidableEq


def Grant.applies (g : Grant) (o : Order) :=
  {g.issued with atTime := o.atTime, permit := o.permit} == o &&
    g.issued.atTime.through o.atTime &&
    g.expires.all (o.atTime.earlier ·) && g.revoked.all (o.atTime.earlier ·)

def Grant.InScope (g : Grant) (o : Order) :=
  g.issued.account = o.account ∧ g.issued.owner = o.owner ∧
  g.issued.creditor = o.creditor ∧ g.issued.debt = o.debt ∧
  g.issued.deal = o.deal ∧ g.issued.currency = o.currency ∧
  g.issued.atTime.through o.atTime = true ∧
  (∀ t, g.expires = some t → o.atTime.earlier t = true) ∧
  (∀ t, g.revoked = some t → o.atTime.earlier t = true)

theorem Grant.applies_iff (g : Grant) (o : Order) : g.applies o = true ↔ g.InScope o := by
  cases o
  cases e : g.expires <;> cases r : g.revoked <;>
    simp [applies, InScope, e, r, Option.all, and_assoc]

def Grant.right (g : Grant) (o : Order) : Evidence :=
  if g.applies o then g.issued.permit else .no

theorem Grant.right_iff (g : Grant) (o : Order) :
    g.right o = .yes ↔ g.InScope o ∧ g.issued.permit = .yes := by
  rw [← applies_iff]
  cases h : g.applies o <;> simp [right,h]

theorem Grant.stopped {g : Grant} {o : Order} {t : Moment}
    (stop : g.expires = some t ∨ g.revoked = some t) (byNow : t.through o.atTime = true) :
    g.right o = .no := by
  have off : ¬g.applies o = true := by
    intro on
    obtain ⟨_,_,_,_,_,_,_,e,r⟩ := (applies_iff ..).mp on
    have late := stop.elim (e t) (r t)
    rw [Moment.before_iff] at late
    rw [Moment.through_iff] at byNow
    omega
  simp [right,off]



structure Book where
  cited : Grant
  other : Option Grant := none
  deriving Repr, DecidableEq

def Book.additional (b : Book) (o : Order) :=
  match b.other with
  | none => Evidence.no
  | some g => g.right o

def Book.distinct (b : Book) := b.other.all fun g => g.number != b.cited.number



def Book.access (b : Book) (o : Order) :=
  if b.distinct then
    Evidence.conclude ((b.cited.right o).options.bind fun x =>
      (b.additional o).options.map fun y => x || y) id
  else .conflict

theorem Book.access_iff (b : Book) (o : Order) (z : Bool) :
    (b.access o).allows z = true ↔
    (∀ g, b.other = some g → g.number ≠ b.cited.number) ∧
    ∃ x y, (b.cited.right o).allows x = true ∧ (b.additional o).allows y = true ∧ (x || y) = z := by
  have dist : b.distinct = true ↔ ∀ g, b.other = some g → g.number ≠ b.cited.number := by
    cases m : b.other <;> simp [distinct, m, Option.all]
  rw [← dist]
  unfold access
  split
  · rename_i h
    simp only [h, true_and, Evidence.conclude_iff, Joint.collect, List.mem_map,
      Evidence.option_iff, id_eq]
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,eq⟩
      exact ⟨x,y,hx,hy,eq⟩
    · rintro ⟨x,y,hx,hy,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
  · rename_i h
    simp [h,Evidence.allows]




def Book.current (b : Book) (a : Docket) : Docket :=
  let o := a.bank.order
  {a with bank := {a.bank with order := {o with permit := o.permit.meet (b.access o)}}}

theorem Book.known_iff (b : Book) (a : Docket) (c : Choice) :
    Known (b.current a) c ↔ Known a c ∧
    (∀ g, b.other = some g → g.number ≠ b.cited.number) ∧
    ∃ x y, (b.cited.right a.bank.order).allows x = true ∧
      (b.additional a.bank.order).allows y = true ∧ (x || y) = c.accessNow := by
  simp only [Known, current, Evidence.meet_iff, access_iff, and_assoc]




def Book.attempt (b : Book) (v : View) (a : Docket) (d : Presentation.Demand)
    (i : Tried.File) (w : World) : Option Result := do
  guard (b.cited.right i.before.order == .yes)
  let x ← Add.here v (Tried.earlier a i) i.instruction.time ⟨w,true⟩
  guard (failed a d i x)
  return x

theorem Book.attempt_iff (b : Book) (v a d i w x) :
    b.attempt v a d i w = some x ↔
    b.cited.InScope i.before.order ∧ b.cited.issued.permit = .yes ∧
    Slice v (Tried.earlier a i) i.instruction.time ⟨w,true⟩ x ∧ Failed a d i x := by
  simp [attempt,guard,Option.bind_eq_some,Grant.right_iff,slice_iff,failed_iff,and_assoc]


def Book.answer (b : Book) (v : View) (a : Docket) (d : Presentation.Demand) :=
  examine v (b.current a) d



def Book.check (b : Book) (v : View) (a : Docket) (d : Presentation.Demand)
    (i : Tried.File) (c : Choice) :=
  if b.cited.right i.before.order = .yes then explain v (b.current a) d i c else none

theorem Book.check_iff (b : Book) (v a d i c r) :
    b.check v a d i c = some r ↔
    b.cited.InScope i.before.order ∧ b.cited.issued.permit = .yes ∧
      explain v (b.current a) d i c = some r := by
  rw [← and_assoc, ← Grant.right_iff]
  unfold check
  split <;> simp_all



def Book.readings (b : Book) (v : View) (a : Docket) (d : Presentation.Demand)
    (i : Tried.File) :=
  (choices (b.current a)).filterMap fun c => (b.check v a d i c).map (Prod.mk c)

private theorem filtered {α β : Type} (f : α → Option β) (xs : List α) (y : β) :
    y ∈ xs.filterMap f ↔ ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons x xs ih =>
    cases h : f x <;> simp [List.filterMap,h,ih,or_and_right,exists_or,eq_comm]

theorem Book.membership (b : Book) (v a d i c r) :
    (c,r) ∈ b.readings v a d i ↔ b.check v a d i c = some r := by
  simp only [readings, filtered, Option.map_eq_some', Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,k,rfl,rfl⟩
    exact k
  · intro h
    have y := ((explain_iff ..).mp ((check_iff ..).mp h).2.2).2.2.2.1
    exact ⟨_,(choices_iff ..).mpr ((Add.oneReading ..).mp y).1,_,h,rfl,rfl⟩

theorem Book.pair_iff (b : Book) (v a d i c r) :
    (c,r) ∈ b.readings v a d i ↔
    b.attempt v a d i c.path = some r.first ∧ Related a d i ∧
    Add.here v (b.current a) d.time c = some r.second ∧ b.answer v a d = some r.aggregate := by
  rw [membership,check_iff,explain_iff,attempt_iff,←slice_iff]
  simp only [and_assoc]
  rfl




theorem Book.readings_iff (b : Book) (v a d i c r) :
    (c,r) ∈ b.readings v a d i ↔
    b.cited.InScope i.before.order ∧ b.cited.issued.permit = .yes ∧
    Slice v (Tried.earlier a i) i.instruction.time (prior c) r.first ∧
    Failed a d i r.first ∧ Related a d i ∧
    Slice v (b.current a) d.time c r.second ∧ Linked a d ∧
    ∃ rows, consult v (b.current a) d.time = some rows ∧ NoGap rows ∧
      Evidence.conclude (allAmounts rows) (answerAt d.what.amount) = r.aggregate := by
  rw [membership, check_iff, explain_iff, slice_iff, slice_iff, examine_iff]
  rfl

end Dogma.DebitExpiry
