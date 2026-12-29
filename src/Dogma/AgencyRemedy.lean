import Dogma.AgencyRepair
import Dogma.RepairPay



set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Redress.Replacement.Repair.Postings
open Agency Agency.Posted Agency.Ledger

def scenario (v f xs) (x : Rights.Case) :=
  {x with order:={x.order with c:=project v f xs x.order.c}}

def decision (v f xs) (x : Rights.Case) :=
  let k := x.order
  award v f xs k.rule k.c k.j k.scale k.opening x.asOf

def numbers (x : Rights.Case) (ys : Pay.Log) (t : Moment) :=
  x.order.opening.uid ::
  ((match x.starts with | .placed => [] | .complete _ a => [a.uid]) ++
   (match x.expense with
    | none => []
    | some a => a.cost.invoice.uid :: (Billing.present a.cost t).map Item.uid) ++
   (Pay.money (Pay.before ys t)).map Item.uid)

def marked (x : Rights.Case) (ys : Pay.Log) (t : Moment) :=
  (prior x.order.c t).all fun e => decide (e.uid ∉ numbers x ys t)

def Separate (x : Rights.Case) (ys : Pay.Log) (t : Moment) :=
  ∀ e∈prior x.order.c t, e.uid ∉ numbers x ys t

theorem marked_iff (x ys t) : marked x ys t=true ↔ Separate x ys t := by
  simp [marked,Separate,List.all_eq_true]

inductive Issue where
  | register | duplicate | refused | reassess | papers | earlier | incompatible
  deriving DecidableEq, Repr

def gate (v : Recipient.Reading) (f : Recipient.File) (xs : List Leg) (x : Rights.Case) : Option Issue :=
  if book f xs x.order.c ≠ true then some .register
  else if marked x [] x.asOf ≠ true then some .duplicate
  else if decision v f xs x ≠ some true then some .refused
  else if total v f xs x.asOf ≠ 0 then some .reassess
  else if Rights.valid (scenario v f xs x) ≠ true then some .papers
  else none

def Ready (v f xs) (x : Rights.Case) :=
  Full f xs x.order.c ∧ Separate x [] x.asOf ∧ decision v f xs x=some true ∧
    total v f xs x.asOf=0 ∧ Rights.Valid (scenario v f xs x)

theorem gate_iff (v f xs x) : gate v f xs x=none ↔ Ready v f xs x := by
  simp only [gate,Ready,←book_iff,←marked_iff,←Rights.approved]
  repeat' split
  all_goals simp_all

theorem dates (v f xs x) (h : Ready v f xs x) :
    total v f xs x.order.j.start=0 ∧ total v f xs x.asOf=0 := by
  refine ⟨?_,h.2.2.2.1⟩
  apply Classical.byContradiction
  intro a
  exact noSubstitution v f xs x.order.rule x.order.c x.order.j x.order.scale
    x.order.opening x.asOf (Nat.pos_of_ne_zero a) h.2.2.1

theorem physicalBasis (v f xs x) (h : Ready v f xs x) :
    (∀ k, count k (allRows (fun a => a.first::a.later) xs) ≤ 1) ∧
    ∀ e∈(scenario v f xs x).order.c.history,
     Qualifies x.order.c.q.debt e ∧ ∃ y∈x.order.c.history,
      e.uid=y.uid ∧ e.time=y.time ∧ e.deal=y.deal ∧
      e.what.object=y.what.object ∧ e.what.units=y.what.units := by
  have p := h.1.2.2.1
  refine ⟨(paid v f xs x.asOf p).2.2,?_⟩
  intro e a
  rw [h.1.1,h.1.2.1]
  exact source v f xs p e a
end Dogma.Redress.Replacement.Repair.Postings
