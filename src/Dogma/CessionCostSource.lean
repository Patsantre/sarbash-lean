import Dogma.CessionNoticeForms
import Obligations.ClaimTransferCosts
set_option autoImplicit false
namespace Dogma.Cession.Cost


inductive Reading where | proposal | paragraph
  deriving Repr, DecidableEq
inductive Origin where | outside | special | usual
  deriving Repr, DecidableEq

structure Facts where
  r : Right
  event : Event
  approved : Bool
  votes : List Approval
  citizen : Bool
  unit : Key
  special : Bool := false
  acceptedExpense : Bool := false
  deriving Repr, DecidableEq

def voluntary : Basis → Bool
  | .agreement _ => true
  | _ => false

def applies (v : Reading) (f : Facts) (t : Moment) :=
  (change f.r f.event t f.approved).isSome && voluntary f.event.cause &&
    !yes f.event.move f.event.move.debtor f.event.move.date f.votes &&
    (v == Reading.proposal || f.citizen)

def source (v : Reading) (f : Facts) (t : Moment) :=
  if !applies v f t then Origin.outside else if f.special then .special else .usual

def Covers (v : Reading) (f : Facts) (t : Moment) :=
  (∃ s, Change f.r f.event t f.approved s) ∧
  (∃ a, f.event.cause = .agreement a) ∧
  yes f.event.move f.event.move.debtor f.event.move.date f.votes = false ∧
  (v = .proposal ∨ f.citizen = true)

theorem applies_iff (v : Reading) (f : Facts) (t : Moment) :
    applies v f t = true ↔ Covers v f t := by
  have a : voluntary f.event.cause = true ↔ ∃ c, f.event.cause = .agreement c := by
    cases f.event.cause <;> simp [voluntary]
  unfold applies Covers
  simp only [←change_iff,←a]
  cases change f.r f.event t f.approved <;> simp [and_assoc]

theorem source_iff (v : Reading) (f : Facts) (t : Moment) :
    (source v f t = .usual ↔ Covers v f t ∧ f.special=false) ∧
    (source v f t = .special ↔ Covers v f t ∧ f.special=true) ∧
    (source v f t = .outside ↔ ¬ Covers v f t) := by
  simp only [source,←applies_iff]
  cases applies v f t <;> cases f.special <;> simp

theorem distinct (v : Reading) (f : Facts) (t : Moment) (c : Bool) :
    source v {f with acceptedExpense:=c} t = source v f t := rfl

structure Forecast where
  move : Move
  unit : Key
  estimate : Nat
  significant : Bool
  attributed : Bool
  deriving Repr, DecidableEq

def before (v : Reading) (f : Facts) (t : Moment) (x : Forecast) :=
  v == Reading.proposal && source v f t == Origin.usual && x.move==f.event.move &&
  x.unit==f.unit && x.attributed && x.significant && decide (0 < x.estimate)

theorem forecast_iff (v : Reading) (f : Facts) (t : Moment) (x : Forecast) :
    before v f t x = true ↔ v = .proposal ∧ source v f t = .usual ∧
    x.move=f.event.move ∧ x.unit=f.unit ∧ x.attributed=true ∧ x.significant=true ∧ 0<x.estimate := by
  simp [before,and_assoc]

inductive Entry where
 | fee (reference : Move) (who : Person) (unit actual ordinary : Nat) (necessary caused : Bool)
 | paid (sale : Move) (d : Delivery)
 deriving DecidableEq, Repr

structure Totals where
  actual : Nat := 0
  ordinary : Nat := 0
  positive : Nat := 0
  old : Nat := 0
  buyer : Nat := 0
  deriving DecidableEq, Repr

def cost (v : Reading) (f : Facts) (x : Item Entry) (k : Move) (p u : Key) (need caused : Bool) :=
  x.deal == f.event.move.deal && k == f.event.move && p == f.event.move.debtor &&
    u == f.unit && caused && (v == Reading.proposal || need) && f.event.move.date.through x.time

theorem cost_iff (v : Reading) (f : Facts) (x : Item Entry) (k : Move) (p u : Key) (need caused : Bool) :
    cost v f x k p u need caused = true ↔ x.deal=f.event.move.deal ∧ k=f.event.move ∧
      p=f.event.move.debtor ∧ u=f.unit ∧ caused=true ∧ (v = .proposal ∨ need=true) ∧
      f.event.move.date.through x.time=true := by simp [cost,and_assoc]

def matchesPay (f : Facts) (x : Item Entry) (m : Move) (d : Delivery) :=
  x.deal == f.event.move.deal && m == f.event.move && d.forKey == m.id &&
    d.recipient == f.event.move.debtor && d.object == .money f.unit

def add (v : Reading) (f : Facts) (z : Totals) (x : Item Entry) :=
  match x.what with
  | .fee k p u a o n g =>
    if cost v f x k p u n g then
      {z with actual:=z.actual+a,ordinary:=z.ordinary+o,positive:=z.positive+(a-o)}
    else z
  | .paid m d =>
    if matchesPay f x m d then
      if d.giver = f.event.move.old then {z with old:=z.old+d.units}
      else if d.giver = f.event.move.next then {z with buyer:=z.buyer+d.units}
      else z
    else z

theorem refund_iff (f : Facts) (x : Item Entry) (m : Move) (d : Delivery) :
    matchesPay f x m d = true ↔ x.deal=f.event.move.deal ∧ m=f.event.move ∧ d.forKey=m.id ∧
    d.recipient=f.event.move.debtor ∧ d.object=.money f.unit := by simp [matchesPay,and_assoc]

def totals (v : Reading) (f : Facts) (t : Moment) (xs : List (Item Entry)) :=
  (xs.filter (fun x => x.time.through t)).foldl (add v f) {}

theorem step_bound (v : Reading) (f : Facts) (z : Totals) (x : Item Entry)
    (h : z.actual-z.ordinary ≤ z.positive) :
    (add v f z x).actual-(add v f z x).ordinary ≤ (add v f z x).positive := by
  unfold add
  cases x.what with
  | fee k p u a o n g =>
    cases hb : cost v f x k p u n g <;> simp [hb] <;> omega
  | paid m d =>
    simp only
    split
    · split
      · exact h
      · split <;> exact h
    · exact h

theorem bound (v : Reading) (f : Facts) (t : Moment) (xs : List (Item Entry)) :
    let z := totals v f t xs
    z.actual-z.ordinary ≤ z.positive := by
  have aux (l : List (Item Entry)) (z : Totals) (h : z.actual-z.ordinary ≤ z.positive) :
      let a := l.foldl (add v f) z
      a.actual-a.ordinary ≤ a.positive := by
    induction l generalizing z with
    | nil => exact h
    | cons x _ ih => exact ih _ (step_bound v f z x h)
  exact aux _ {} (Nat.le_refl 0)
end Dogma.Cession.Cost
