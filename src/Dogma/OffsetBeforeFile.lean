import Dogma.OffsetFreeWindow
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Window

def later (a b : Moment) := if a.through b then b else a

theorem later_iff (a b t) :
    Moment.through (later a b) t = true ↔ a.through t = true ∧ b.through t = true := by
  unfold later
  split <;> simp only [Moment.through_iff] at * <;> omega

def maturity (f : File) := match f.counter.term with
  | .on d => d
  | _ => f.arose

def lo (f : File) :=
  later (later f.basis f.arose) (later (maturity f)
    (later (byThen f) (if f.mayPay then byThen f else f.price.initial.terms.due)))

def Eligible (f : File) (t : Moment) :=
  f.basis.through t = true ∧ f.arose.through t = true ∧
  Mature t f.counter.term ∧ (byThen f).through t = true ∧
  (f.mayPay = true ∨ f.price.initial.terms.due.through t = true)

theorem lo_iff (f t) : (lo f).through t = true ↔ Eligible f t := by
  simp only [lo,later_iff,Eligible,←due_iff]
  cases k : f.counter.term <;> cases f.mayPay <;>
    simp [maturity,k,due,and_assoc]

theorem interval (f m xs) : free (lo f) m xs = true ↔
    ∃ t, Eligible f t ∧ t.earlier m = true ∧ Clear xs t := by
  simp only [finite,Open,lo_iff]



structure FileBars where
  original : Bond
  counter : Bond
  complete : Evidence
  xs : List Bar
  deriving Repr, DecidableEq

def survey (f : File) (t : Moment) (b : FileBars) : Option File := do
  guard (b.original == f.price.initial.b && b.counter == f.counter.b &&
    b.complete == .yes && b.xs.all (fun x => x.since.earlier x.untilAt) &&
    f.recordedBirth.isSome && fitsDate f)
  let .received u := Cut.boundary f.mail f.price.event.move t | none
  return {f with freeBefore:=free (lo f) u b.xs}

theorem certified (f t b z) (h : survey f t b = some z) :
    ∃ u, Cut.boundary f.mail f.price.event.move t = .received u ∧
      (z.freeBefore = true ↔ ∃ p, Eligible f p ∧ p.earlier u = true ∧ Clear b.xs p) := by
  cases k : Cut.boundary f.mail f.price.event.move t <;> simp [survey,k,guard] at h
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,rfl,interval ..⟩



inductive Recall where | someEarlier | alsoAtNotice deriving DecidableEq, Repr

def clearAt (xs : List Bar) (t : Moment) :=
  xs.all (fun b => !b.since.through t || b.untilAt.through t)

theorem clearAt_iff (xs t) : clearAt xs t=true ↔ Clear xs t := by
  simp only [clearAt,Clear,List.all_eq_true]
  apply forall_congr';intro b
  apply forall_congr';intro _
  cases b.since.through t <;> simp

def allowed (a : Recall) (v : Cut.View) (b : FileBars) (u t : Moment) :=
  clearAt b.xs t &&
    (v != .realBefore || a==Recall.someEarlier || clearAt b.xs u)

theorem allowed_iff (a v b u t) : allowed a v b u t=true ↔
    Clear b.xs t ∧ (v=.realBefore → a=.alsoAtNotice → Clear b.xs u) := by
  cases v <;> cases a <;> simp [allowed,clearAt_iff]



def screen (ok : Bool) : Verified.Outcome → Verified.Outcome
  | .posted s z => if ok then .posted s z else .prohibited
  | other => other

theorem screened (ok : Bool) (x : Except Refusal Verified.Outcome) s z :
    x.map (screen ok)=.ok (.posted s z) ↔ ok=true ∧ x=.ok (.posted s z) := by
  cases x with
  | error _ => simp [Except.map]
  | ok r => cases r <;> cases ok <;> simp [Except.map,screen]

def review (f : File) (t : Moment) (b : FileBars) (n : Item Statement) (v : Cut.View)
    (a := Recall.alsoAtNotice) := do
  guard (n.what.received == some t)
  let z ← survey f t b
  let .received u := Cut.boundary f.mail f.price.event.move t | none
  return (Verified.report {law:={view:=v}} {} z n t t).map (screen (allowed a v b u t))

theorem posted (f t b n v a s k) :
    review f t b n v a=some (.ok (.posted s k)) ↔
    n.what.received=some t ∧ ∃ z u, survey f t b=some z ∧
      Cut.boundary f.mail f.price.event.move t=.received u ∧
      Clear b.xs t ∧ (v=.realBefore → a=.alsoAtNotice → Clear b.xs u) ∧
      Verified.report {law:={view:=v}} {} z n t t=.ok (.posted s k) := by
  cases p : survey f t b <;>
    cases h : Cut.boundary f.mail f.price.event.move t <;>
      simp [review,guard,p,h,screened,allowed_iff,and_assoc]

theorem noLaterBar (f t b n v a s k) (ok : review f t b n v a=some (.ok (.posted s k))) :
    Clear b.xs t := by
  obtain ⟨_,_,_,_,_,p,_⟩ := (posted ..).mp ok
  exact p

end Dogma.Offset.Triangle.ByAssignment.Current.Window
