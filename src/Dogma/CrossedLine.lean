import Dogma.CrossedRoute
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)

open GiftProposal.Partition (Span Feasible)
open ReturnBeforeExpense.PaperTotal (Indexed Enabled Visible)
open ReturnToDebtor (View)




structure Split where
  source : EventId
  lawful : Nat
  paper : Option Nat
  deriving DecidableEq, Repr

def exact (ds : List Split) (j : EventId) := ds.filter fun x => x.source==j

def sized (d : Dossier) (t : Inbox.Result) (p : Split) :=
  t.items.any fun x => x.event.source==p.source &&
    decide (p.lawful < x.expense ∧ p.lawful + x.direct + x.event.regained ≤ x.expense) &&
    (match p.paper with
     | none => true
     | some k => d.question.plan.trigger==.filing1239 &&
       d.prior.documents.any fun u => u.filing.source==p.source && u.key==k)

def complete (d : Dossier) (t : Inbox.Result) (ds : List Split) :=
  (ds.all fun p => decide (exact ds p.source=[p]) && sized d t p) &&
  (t.items.all fun x => ds.any fun p => p.source==x.event.source)

def Complete (d : Dossier) (t : Inbox.Result) (ds : List Split) :=
  (∀ p ∈ ds, exact ds p.source=[p] ∧ sized d t p=true) ∧
  (∀ x ∈ t.items, ∃ p ∈ ds, p.source=x.event.source)

theorem complete_iff (d t ds) : complete d t ds=true ↔ Complete d t ds := by
  simp only [complete,Complete,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq]

theorem oneSplit (d t ds) (a : Complete d t ds) (p q) (l : p ∈ ds) (r : q ∈ ds)
    (e : p.source=q.source) : p=q := by
  have h := (a.1 p l).1
  rw [e,(a.1 q r).1] at h
  simpa using h.symm

def info (d : Dossier) (w : Version) (a : Series.Entry) :=
  ReturnToDebtor.view d.packet d.question w.hearing a

def receipt (x : ReturnToDebtor.View) :=
  match x.event.decision with
  | .due _ _ _ _ => true
  | _ => false

def genuine (x : ReturnToDebtor.View) :=
  x.event.elected==some .repeatRegress && (receipt x || x.event.decision==.partialFiling)

def dated (d : Dossier) (a : Series.Entry) (x : ReturnToDebtor.View) (k : Nat) (u : Integrated.Document) :=
  let j := x.event.source
  let l := unit j u
  u.key==k && decide (onSource d j=[u]) && indexed d a.history u &&
  enabled a.history d.question.plan x.event.permitted l && visible a.history l &&
  genuine x && x.event.regained==0

def Dated (d : Dossier) (a : Series.Entry) (x : ReturnToDebtor.View) (k : Nat) (u : Integrated.Document) :=
  let j := x.event.source
  let l := unit j u
  u.key=k ∧ onSource d j=[u] ∧ Indexed d a.history u ∧
  Enabled a.history d.question.plan x.event.permitted l ∧ Visible a.history l ∧
  x.event.elected=some .repeatRegress ∧
  ((∃ v w n r, x.event.decision=.due v w n r) ∨ x.event.decision=.partialFiling) ∧
  x.event.regained=0

theorem receipt_iff (x) : receipt x=true ↔ ∃ v w n r, x.event.decision=.due v w n r := by
  cases h : x.event.decision <;> simp [receipt,h]

theorem dated_iff (d a x k u) : dated d a x k u=true ↔ Dated d a x k u := by
  simp only [dated,Dated,genuine,receipt_iff,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq,ReturnBeforeExpense.PaperTotal.indexed_iff,
    ReturnBeforeExpense.PaperTotal.visible_iff,ReturnBeforeExpense.PaperTotal.enabled_iff,and_assoc]

def measure (d : Dossier) (w : Version) (a : Series.Entry) (p : Split) : Option Nat :=
  let x := info d w a
  match d.question.plan.trigger,p.paper with
  | .receipt1238,none => if receipt x then some x.expense else none
  | .filing1239,some k =>
    match onSource d p.source with
    | [u] => if dated d a x k u then some u.filing.amount else none
    | _ => none
  | _,_ => none

def allowed (d : Dossier) (w : Version) (a : Series.Entry) (p : Split) (n : Nat) :=
  let x := info d w a
  (d.question.plan.trigger=.receipt1238 ∧ p.paper=none ∧
    (∃ v y f r, x.event.decision=.due v y f r) ∧ x.expense=n) ∨
  (d.question.plan.trigger=.filing1239 ∧ ∃ k u, p.paper=some k ∧
    onSource d p.source=[u] ∧ Dated d a x k u ∧ u.filing.amount=n)

theorem measure_iff (d w a p n) : measure d w a p=some n ↔ allowed d w a p n := by
  cases h : d.question.plan.trigger <;> cases g : p.paper <;>
    simp [measure,allowed,h,g,receipt_iff]
  cases e : onSource d p.source with
  | nil => simp
  | cons u us => cases us <;> simp [dated_iff]

def amount (d : Dossier) (w : Version) (a : Series.Entry) (p : Split) : Option GiftProposal.Partition.Line := do
  let x := info d w a
  let n ← measure d w a p
  let s ← interval x.expense n p.lawful x.event.regained
  return ⟨x.event.source,x.debtor,x.creditor,n,s⟩
end Dogma.Repeat.Crossed
