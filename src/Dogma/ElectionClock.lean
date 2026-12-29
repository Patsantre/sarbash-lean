import Dogma.ElectionEvidence
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Alternative.Clock

def moment (c : Counting) (x : Event) : Option Moment :=
  match x.what.way with
  | .written l => match c with | .sent => some l.sent | .reached => l.arrival
  | _ => some x.time

def row (c : Counting) (t : Moment) (x : Event) : Option Event := do
  let d ← moment c x
  if d.through t then some {x with time:=d} else none

theorem dated (c t x y) : row c t x=some y ↔
    ∃ d, moment c x=some d ∧ d.through t=true ∧ y={x with time:=d} := by
  cases h : moment c x <;> simp [row,h]
  intro; exact eq_comm

theorem posting (t) (x : Event) (l) (e : x.what.way=.written l) :
    row .sent t x=some {x with time:=l.sent} ↔ l.sent.through t=true := by
  simp [dated,moment,e]

theorem receipt (t) (x : Event) (l y) (e : x.what.way=.written l) :
    row .reached t x=some y ↔
      ∃ d, l.arrival=some d ∧ d.through t=true ∧ y={x with time:=d} := by
  simp [dated,moment,e]

def add (x : Event) : List Event → List Event
  | [] => [x]
  | y::ys => if x.time.earlier y.time then x::y::ys else y::add x ys

theorem added (x xs y) : y ∈ add x xs ↔ y=x ∨ y∈xs := by
  induction xs with
  | nil => simp [add]
  | cons a rest ih =>
    rw [add]
    split <;> simp [ih,or_left_comm]

def timeline (c : Counting) (t : Moment) : List Event → List Event
  | [] => []
  | x::xs =>
    match row c t x with
    | none => timeline c t xs
    | some z => add z (timeline c t xs)

theorem image (c t xs y) : y ∈ timeline c t xs ↔ ∃ x ∈ xs, row c t x=some y := by
  induction xs with
  | nil => simp [timeline]
  | cons a rest ih =>
    cases h : row c t a <;> simp [timeline,h,added,ih,or_and_right,exists_or] <;> simp [eq_comm]

inductive Decision where
  | impossibleDates
  | duplicate
  | orderOpen
  | outside
  | decided (z : Ask)
  deriving DecidableEq, Repr

def decideAt (v : View) (a : Case) (t : Moment) (xs : List Event) :=
  let ys := timeline v.count t xs
  if !xs.all coherent then Decision.impossibleDates
  else if !EventKeys.distinct (xs.map Item.uid) then .duplicate
  else if !Trace.ordered ys then .orderOpen
  else match result v a t ys with
      | none => .outside
      | some z => .decided z

theorem decided_iff (v a t xs z) : decideAt v a t xs=.decided z ↔
    (∀ x ∈ xs, coherent x=true) ∧ EventKeys.Unique (xs.map Item.uid) ∧
    Trace.Admissible (timeline v.count t xs) ∧ result v a t (timeline v.count t xs)=some z := by
  simp only [decideAt,←EventKeys.distinct_iff,←Trace.ordered_iff,←List.all_eq_true]
  cases xs.all coherent <;> cases EventKeys.distinct (xs.map Item.uid) <;>
    cases Trace.ordered (timeline v.count t xs) <;>
    cases result v a t (timeline v.count t xs) <;> simp

theorem claim (v a t xs d) : decideAt v a t xs=.decided (.claim d) ↔
    let ys := timeline v.count t xs
    (∀ x ∈ xs, coherent x=true) ∧ EventKeys.Unique (xs.map Item.uid) ∧
    ∃ e, Well a t ys ∧ Decisive v a t ys e ∧
      (¬ ∃ y ∈ ys, Performed a e t y) ∧ owes a e.what.act=d := by
  rw [decided_iff,claim_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨And.right,fun k => ⟨by obtain ⟨_,w,_⟩ := k;exact w.2.2.1,k⟩⟩

theorem noThirdDate (v a t) (x : Event) (l u xs) (e : x.what.way=.written l) :
    decideAt v a t (x::xs)=decideAt v a t ({x with time:=u}::xs) := by
  have k : row v.count t x=row v.count t {x with time:=u} := by
    simp [row,moment,e]
  simp [decideAt,timeline,k,coherent,e]
end Dogma.Alternative.Clock
