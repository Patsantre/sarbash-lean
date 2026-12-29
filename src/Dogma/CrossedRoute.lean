import Dogma.CrossedBook
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)

open ReturnBeforeExpense.TwoReturns (priorMarks)
open GiftProposal (elected choice supplement Agreement)
open ReimbursementCost (received repaid)

def casesOf (d : Dossier) : List (Integrated.Report × Version) :=
  match Inbox.read (whole d) d.packet d.question with
  | .ok ⟨z,u,.ok xs⟩ => xs.bind fun p =>
    (Hearing.accepts d.packet d.question p.2).map fun k => (z,⟨u,p.1,p.2,k⟩)
  | _ => []

def CommonCase (d : Dossier) (z : Integrated.Report) (w : Version) :=
  Inbox.Accepted (whole d) d.packet d.question z w.duty w.letters w.hearing w.plan

theorem cases_iff (d z w) : (z,w) ∈ casesOf d ↔ CommonCase d z w := by
  constructor
  · intro m
    unfold casesOf at m
    split at m
    · next x u xs h =>
      obtain ⟨⟨ys,b⟩,a,j⟩ := Joint.collect.mp m
      obtain ⟨k,g,t⟩ := List.mem_map.mp j
      cases t
      exact ⟨xs,h,a,g⟩
    · contradiction
  · obtain ⟨u,ys,b,k⟩ := w
    rintro ⟨xs,h,a,j⟩
    rw [casesOf,h]
    exact Joint.collect.mpr ⟨(ys,b),a,List.mem_map.mpr ⟨k,j,rfl⟩⟩

def financial (d : Dossier) (x : ReturnToDebtor.View) :=
  let j := x.event.source
  x.debtor==d.terms.original && x.creditor==d.terms.creditor &&
  d.events.any (fun e => e.id==j && e.debt==d.terms.debt &&
    decide (0<x.expense) && ReimbursementCost.face d.terms e==x.expense) &&
  x.event.received==expense d.book j && x.event.received==received j d.book.rows &&
  x.event.regained==repaid d j && x.event.received+x.direct==x.event.paid &&
  decide (x.event.paid≤x.expense)

def applies (d : Dossier) (z : Integrated.Report) (w : Version) :=
  let t := table d w
  let pick := elected z t
  let observes := fun j path => t.items.any fun x =>
    x.event.source==j && x.event.elected==some path
  (t.items.all fun x => financial d x && decide (Inbox.Only.rows t x.event.source=[x]) &&
    x.event.elected==pick x.event.source) &&
  (priorMarks d).all (fun r => observes r.source .refund) &&
  d.book.rows.all (fun r => observes r.wire.source .repeatRegress) &&
  d.prior.payouts.all (fun r => observes r.source .repeatRegress) &&
  d.prior.base.offers.all (fun r => r.pool != .excess || observes r.source r.path)

def Observes (t : Inbox.Result) (j : EventId) (p : Path) :=
  ∃ x ∈ t.items, x.event.source=j ∧ x.event.elected=some p

def Acts (d : Dossier) (z : Integrated.Report) (w : Version) :=
  let t := table d w
  (∀ x ∈ t.items, financial d x=true ∧ Inbox.Only.rows t x.event.source=[x] ∧
    x.event.elected=elected z t x.event.source) ∧
  (∀ r ∈ priorMarks d, Observes t r.source .refund) ∧
  (∀ r ∈ d.book.rows, Observes t r.wire.source .repeatRegress) ∧
  (∀ r ∈ d.prior.payouts, Observes t r.source .repeatRegress) ∧
  (∀ r ∈ d.prior.base.offers, r.pool≠.excess ∨ Observes t r.source r.path)

theorem acts_iff (d z w) : applies d z w=true ↔ Acts d z w := by
  simp only [applies,Acts,Observes,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,and_assoc]

structure Record (d : Dossier) (z : Integrated.Report) (w : Version) : Prop where
  journal : Guarded d
  common : CommonCase d z w
  acts : Acts d z w

variable {d : Dossier} {z : Integrated.Report} {w : Version}

theorem Record.choices (g : Record d z w) :
    ∃ π χ, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (whole d).input z.answer π ∧
    Agreement (whole d) z χ ∧
    (∀ x ∈ (table d w).items, x.event.elected=χ x.event.source .excess) ∧
    (∀ m ∈ priorMarks d, χ m.source .excess=some .refund) ∧
    (∀ r ∈ d.book.rows, χ r.wire.source .excess=some .repeatRegress) ∧
    ∀ r ∈ d.prior.payouts, χ r.source .excess=some .repeatRegress := by
  obtain ⟨π,_,ev,l,u,_⟩ := Inbox.sameBook g.common
  obtain ⟨a,b,c,f,_⟩ := g.acts
  have marked {i p} (e : Observes (table d w) i p) : elected z (table d w) i=some p := by
    obtain ⟨x,j,rfl,h⟩ := e
    exact ((a x j).2.2.symm.trans h)
  exact ⟨π,_,l,u,GiftProposal.agreement ev l (supplement (table d w)),
    fun x j => (a x j).2.2,fun m j => marked (b m j),
    fun m j => marked (c m j),fun m j => marked (f m j)⟩

theorem Record.separate (g : Record d z w) (a b) (p : a ∈ priorMarks d)
    (v : b ∈ d.book.rows) : a.source≠b.wire.source := by
  obtain ⟨_,_,_,_,_,_,k,q,_⟩ := g.choices
  intro h
  have t := k a p
  rw [h,q b v] at t
  contradiction

theorem Record.money (g : Record d z w) (x) (m : x ∈ (table d w).items) :
    x.debtor=d.terms.original ∧ x.creditor=d.terms.creditor ∧
    (∃ e ∈ d.events, e.id=x.event.source ∧ e.debt=d.terms.debt ∧
      0<x.expense ∧ e.fact=.paid d.terms.surety d.terms.creditor d.terms.original x.expense) ∧
    x.event.received=expense d.book x.event.source ∧
    x.event.regained=repaid d x.event.source ∧ x.event.received+x.direct=x.event.paid ∧
    x.event.paid≤x.expense := by
  have h := (g.acts.1 _ m).1
  simp only [financial,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,beq_iff_eq,
    and_assoc] at h
  obtain ⟨a,b,⟨e,i,j,k,u,v⟩,c,_,f,r⟩ := h
  exact ⟨a,b,⟨e,i,j,k,u,(ReimbursementCost.face_iff _ _ _ u).mp v⟩,c,f,r⟩
end Dogma.Repeat.Crossed
