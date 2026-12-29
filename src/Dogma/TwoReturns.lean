import Dogma.ReturnBeforeExpenseBalance
import Dogma.SeparateAnswers
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Dogma.Repeat.ReturnBeforeExpense.TwoReturns
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense title)
open Inbox.Bases






def priorMarks (d : Dossier) := d.prior.base.story.rules.reimbursements
def main (d : Dossier) := comparison (basis d)

def basics (d : Dossier) (ns : List Note) :=
  ReimbursementCost.verify d.terms d.events d.book &&
    d.book.rows.all (ReimbursementCost.own d.book) &&
    d.prior.base.offers.isEmpty && simultaneous (actual d) d.packet &&
    apartFromTime d && d.prior.payouts.all (paperFree d) && d.prior.payouts.all (inJournal d) &&
    (ns.all fun x => decide (x.row ∈ d.prior.payouts)) &&
    (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Basics (d : Dossier) (ns : List Note) :=
  ReimbursementCost.Verified d.terms d.events d.book ∧
  (∀ r ∈ d.book.rows, ReimbursementCost.own d.book r=true) ∧
  d.prior.base.offers=[] ∧ OneCut (actual d) d.packet ∧ apartFromTime d=true ∧
  (∀ r ∈ d.prior.payouts, ∀ x ∈ d.prior.documents, x.key≠r.id ∧ stampOf x≠atEvent r.event) ∧
  (∀ r ∈ d.prior.payouts, (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r]) ∧
  (∀ x ∈ ns, x.row ∈ d.prior.payouts) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem basics_iff (d ns) : basics d ns=true ↔ Basics d ns := by
  have ee {α : Type} (xs : List α) : xs.isEmpty=true ↔ xs=[] := by
    cases xs <;> simp [List.isEmpty]
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [basics,Basics,Bool.and_eq_true,ReimbursementCost.verify_iff,ee,simultaneous_iff,
    paperFree,inJournal,List.all_eq_true,bne_iff_ne,decide_eq_true_eq,nn,and_assoc]

theorem previousFrame (d ns) : ReturnBeforeExpense.Frame d ns ↔
    priorMarks d=[] ∧ Basics d ns := by
  simp only [ReturnBeforeExpense.Frame,ReimbursementCost.Ready,ReimbursementCost.Documented,
    priorMarks,Basics,and_assoc]

def apart (d : Dossier) (z : Integrated.Report) (w : Version) (m : Model.Recourse) :=
  Separate.own (main d) z d.question [] m &&
  (table d w).items.all (fun x => x.event.source != m.source) &&
  w.plan.course.all (fun x => Series.origin x != m.source) &&
  d.prior.payouts.all (fun x => x.source != m.source && x.id != m.payment) &&
  d.book.rows.all (fun x => x.wire.source != m.source && x.wire.id != m.payment)

def Apart (d : Dossier) (z : Integrated.Report) (w : Version) (m : Model.Recourse) :=
  Separate.PersonalReturn (main d) z d.question [] m ∧
  (∀ x ∈ (table d w).items, x.event.source ≠ m.source) ∧
  (∀ x ∈ w.plan.course, Series.origin x ≠ m.source) ∧
  (∀ x ∈ d.prior.payouts, x.source ≠ m.source ∧ x.id ≠ m.payment) ∧
  (∀ x ∈ d.book.rows, x.wire.source ≠ m.source ∧ x.wire.id ≠ m.payment)

theorem apart_iff (d z w m) : apart d z w m=true ↔ Apart d z w m := by
  simp only [apart,Apart,Separate.own_iff,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,and_assoc]

def Accepted (d : Dossier) (ns : List Note) (z : Integrated.Report) (w : Version) :=
  Basics d ns ∧ Inbox.Accepted (main d) d.packet d.question z w.duty w.letters w.hearing w.plan ∧
  (∀ m ∈ priorMarks d, Apart d z w m) ∧
  ReimbursementCost.Reconciled (basis d) w.duty (table d w) ∧
  (∀ pre r post, d.prior.payouts=pre++r::post → RowLaw d ns w pre r) ∧
  ∀ x ∈ (table d w).items, Limit d x

def choices (d : Dossier) (ns : List Note) : List (Integrated.Report × Version) :=
  match Integrated.evaluate (main d) strict with
  | .error _ => []
  | .ok z =>
    if basics d ns then
      ((versions d).filter fun w =>
        (priorMarks d).all (apart d z w) && eligiblePlan d ns w).map (Prod.mk z)
    else []

theorem opening_iff (d z w) :
    Inbox.Accepted (main d) d.packet d.question z w.duty w.letters w.hearing w.plan ↔
    Integrated.evaluate (main d) strict=.ok z ∧ w ∈ versions d := by
  rw [Inbox.schedule,versions_iff]
  constructor
  · intro h
    exact ⟨Integrated.graph.mpr ⟨h.1.2.1,h.1.2.2.1⟩,z,h⟩
  · rintro ⟨a,y,h⟩
    have e := Integrated.graph.mpr ⟨h.1.2.1,h.1.2.2.1⟩
    have eq : z=y := Except.ok.inj (a.symm.trans e)
    subst y;exact h

theorem choices_iff (d ns z w) : (z,w) ∈ choices d ns ↔ Accepted d ns z w := by
  simp only [Accepted,opening_iff,←basics_iff]
  cases e : Integrated.evaluate (main d) strict with
  | error a => simp [choices,e]
  | ok a =>
    by_cases h : basics d ns=true
    · simp only [choices,e,h,if_true,List.mem_map,List.mem_filter,Bool.and_eq_true,
        eligiblePlan,ReimbursementCost.reconcile_iff,every_iff,List.nil_append,Prod.mk.injEq,
        Except.ok.injEq,true_and,and_assoc]
      simp only [List.all_eq_true,apart_iff,within_iff]
      constructor
      · rintro ⟨_,g,i,j,k,l,rfl,rfl⟩; exact ⟨rfl,g,i,j,k,l⟩
      · rintro ⟨rfl,g,i,j,k,l⟩; exact ⟨w,g,i,j,k,l,rfl,rfl⟩
    · simp [choices,e,h]

theorem former (d ns w) (p : priorMarks d=[]) :
    (∃ z, (z,w) ∈ choices d ns) ↔ w ∈ (review d ns).accepted := by
  simp only [choices_iff,Accepted,opening_iff,accepted_iff,Law,previousFrame,p,versions_iff]
  constructor
  · rintro ⟨_,a,⟨_,j⟩,_,r,s,k⟩; exact ⟨⟨trivial,a⟩,j,r,s,k⟩
  · rintro ⟨⟨_,a⟩,j,r,s,k⟩
    obtain ⟨z,h⟩ := j
    exact ⟨z,a,⟨Integrated.graph.mpr ⟨h.1.2.1,h.1.2.2.1⟩,z,h⟩,by simp,r,s,k⟩

end Dogma.Repeat.ReturnBeforeExpense.TwoReturns
