import Dogma.JoinedPrecision
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset




structure File where
  original : Events
  more : List (Item Delivery)

def valid (f : Events) (x : Item Delivery) :=
  x.what.giver==f.principal.debtor && decide (0<x.what.units) &&
  x.time.earlier f.court.filed && x.time.earlier f.closing.when &&
  (f.history.all fun e => x.uid != e.uid && x.time != e.time)

def Row (f : Events) (x : Item Delivery) :=
  x.what.giver=f.principal.debtor ∧ 0<x.what.units ∧
  x.time.earlier f.court.filed=true ∧ x.time.earlier f.closing.when=true ∧
  ∀ e ∈ f.history, x.uid≠e.uid ∧ x.time≠e.time

theorem valid_iff (f x) : valid f x=true ↔ Row f x := by
  simp [valid,Row,List.all_eq_true,and_assoc]

def inside (b : File) :=
  Trace.ordered (b.original.cash::b.more) && b.more.all (valid b.original)

def Regular (b : File) :=
  b.original.Admissible ∧ Trace.Admissible (b.original.cash::b.more) ∧
  ∀ x ∈ b.more, Row b.original x

theorem ready (b : File) : (b.original.gate=.ready ∧ inside b=true) ↔ Regular b := by
  simp only [Regular,←b.original.supported,inside,Bool.and_eq_true,Trace.ordered_iff,
    List.all_eq_true,valid_iff]

def early (b : File) :=
  b.original.cash :: b.more.filter (fun x => x.time.earlier b.original.testAt)

def late (b : File) :=
  b.more.filter (fun x => !x.time.earlier b.original.testAt)

theorem moment (f : Events) (k : f.Admissible) :
    f.cash.time.earlier f.testAt=true := by
  have ct := k.1.2.2.2.1
  unfold Events.testAt
  cases g : f.letter.what.received with
  | none => exact ct
  | some t =>
    have z := (Trace.ordered_iff _).mpr k.1.1
    simp only [Events.history,g,List.append_assoc,List.cons_append,List.nil_append] at z
    have tail {α : Type} (xs ys : List (Item α)) (a : Trace.ordered (xs++ys)=true) :
        Trace.ordered ys=true := by
      induction xs with
      | nil => exact a
      | cons x xs ih =>
        rw [List.cons_append,Trace.ordered,Bool.and_eq_true] at a
        exact ih a.2
    rw [Trace.ordered,Bool.and_eq_true] at z
    have y := tail _ _ z.2
    rw [Trace.ordered,Bool.and_eq_true,List.all_eq_true] at y
    have m : f.letter.time.earlier t=true := (Bool.and_eq_true _ _ |>.mp
      (y.1 _ (List.mem_cons_self ..))).2
    change f.cash.time.earlier t=true
    rw [Moment.before_iff] at ct m ⊢
    omega

theorem fixed (b : File) (h : Regular b) (x : Item Delivery) :
    (x ∈ early b ↔ x ∈ b.original.cash::b.more ∧ x.time.earlier b.original.testAt=true) ∧
    (x ∈ late b ↔ x ∈ b.original.cash::b.more ∧ x.time.earlier b.original.testAt=false) := by
  simp only [early,late,List.mem_filter,List.mem_cons,Bool.not_eq_true']
  by_cases e : x=b.original.cash
  · subst x;simp [moment _ h.1]
  · simp [e]

theorem unique (b : File) (h : Regular b) (x y : Item Delivery)
    (l : x ∈ early b) (r : y ∈ late b) : x.uid≠y.uid := by
  intro w
  obtain ⟨p,t⟩ := (fixed b h x).1.mp l
  obtain ⟨q,z⟩ := (fixed b h y).2.mp r
  have eq := Trace.unique_id h.2.1 p q w
  subst x
  simp [t] at z

theorem distinctFromAct (b : File) (h : Regular b) (x : Item Delivery) (m : x ∈ b.more) :
    x.time≠b.original.testAt := by
  have g := (h.2.2 _ m).2.2.2.2
  unfold Events.testAt
  cases e : b.original.letter.what.received with
  | none =>
    exact (g ⟨b.original.letter.uid,b.original.letter.deal,b.original.letter.time,.dispatch⟩
      (by simp [Events.history,e,Joint.append])).2
  | some t =>
    exact (g ⟨3,b.original.principal.deal,t,.receive⟩ (by simp [Events.history,e,Joint.append])).2

theorem after (b : File) (h : Regular b) (x : Item Delivery) (j : x ∈ late b) :
    b.original.testAt.earlier x.time=true := by
  have ne := distinctFromAct b h x (List.mem_filter.mp j).1
  have w := ((fixed b h x).2.mp j).2
  have nw := Bool.eq_false_iff.mp w
  simp only [Ne,Moment.before_iff] at nw
  rw [Moment.before_iff]
  apply Classical.byContradiction
  intro e
  apply ne
  cases a : x.time;cases d : b.original.testAt
  rw [a,d] at nw e
  simp only [Moment.mk.injEq]
  dsimp only at nw e
  omega

end Dogma.Joined.Payments
