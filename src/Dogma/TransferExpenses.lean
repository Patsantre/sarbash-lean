import Dogma.TransferPrescription
import Dogma.SuretyPartsDecision
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Supplement
open Collateral

inductive Cause where | defaultByDebtor | answerForAnother
  deriving Repr, DecidableEq

structure Cost where
  uid : Key
  payment : Key
  borneBy : Person
  occurred : Moment
  amount : Nat
  recovered : Nat
  established : Evidence
  causedByDefault : Evidence
  causedByCover : Evidence
  deriving Repr, DecidableEq

def link (c : Cause) (p : Cost) :=
  match c with
  | .defaultByDebtor => p.causedByDefault
  | .answerForAnother => p.causedByCover

def settled (e : Evidence) := e=.yes ∨ e=.no
instance (e) : Decidable (settled e) := by unfold settled; infer_instance

def ready (b : Case) (c : Cause) (p : Cost) :=
  p.payment=b.payment.paid.delivery.uid ∧ p.borneBy=b.payment.i.surety ∧
  p.occurred.through b.cut=true ∧ p.recovered≤p.amount ∧
  settled p.established ∧ settled (link c p)
instance (b c p) : Decidable (ready b c p) := by unfold ready; infer_instance

def owing (c : Cause) (p : Cost) :=
  if p.established=.yes ∧ link c p=.yes then p.amount-p.recovered else 0

def sum : Cause → List Cost → Nat
  | _,[] => 0
  | c,p::ps => owing c p+sum c ps

def assess (b : Case) (c : Cause) (ps : List Cost) :=
  if EventKeys.distinct (ps.map Cost.uid) && ps.all (fun p => decide (ready b c p))
  then some (sum c ps) else none

inductive Counted (b : Case) (c : Cause) : List Cost → Nat → Prop
  | nil : Counted b c [] 0
  | add {p ps n} : ready b c p → Counted b c ps n →
      Counted b c (p::ps) (owing c p+n)

theorem counted (b c ps n) :
    ((∀ p∈ps, ready b c p) ∧ sum c ps=n) ↔ Counted b c ps n := by
  constructor
  · rintro ⟨h,rfl⟩
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      exact .add (h _ (List.mem_cons_self ..)) (ih fun x m => h _ (List.mem_cons_of_mem _ m))
  intro h
  induction h with
  | nil => simp [sum]
  | add a _ ih => simp [sum,a,ih.2]; exact ih.1

theorem assessment (b c ps n) :
    assess b c ps=some n ↔ EventKeys.Unique (ps.map Cost.uid) ∧ Counted b c ps n := by
  simp [assess,EventKeys.distinct_iff,List.all_eq_true,←counted,and_assoc]

theorem exact (c p n) (pos : 0<n) :
    owing c p=n ↔ p.established=.yes ∧ link c p=.yes ∧ n+p.recovered=p.amount := by
  unfold owing
  split
  · rename_i yes; simp only [yes.1,yes.2,true_and];omega
  · rename_i no
    exact iff_of_false (by omega) (fun h => no ⟨h.1,h.2.1⟩)

def asExpense (p : Cost) (c : Cause) : Expense :=
  ⟨p.payment,p.established==.yes,link c p==.yes,p.amount,p.recovered⟩

theorem prior (b c p n) (h : assess b c [p]=some n) :
    n=extraLoss b.payment (asExpense p c) := by
  obtain ⟨_,cnt⟩ := (assessment ..).mp h
  obtain ⟨r,rfl⟩ := (counted ..).mpr cnt
  have t := (r p (List.mem_cons_self ..)).1
  simp [sum,extraLoss,asExpense,owing,t]
end Dogma.Personal.Transfer.Supplement
