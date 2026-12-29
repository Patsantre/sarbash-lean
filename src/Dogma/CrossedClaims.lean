import Dogma.CrossedLine
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)

open GiftProposal.Partition (Feasible)
abbrev Band := GiftProposal.Partition.Line

def lines (d : Dossier) (ds : List Split) (w : Version) :=
  w.plan.course.bind fun a =>
    (exact ds (Series.origin a)).map (amount d w a)

def runs (d : Dossier) (ds : List Split) :=
  (casesOf d).filter fun p =>
    guard d && applies d p.1 p.2 && complete d (table d p.2) ds

def bounds (d : Dossier) (ds : List Split) :=
  (runs d ds).map fun p => lines d ds p.2

theorem runs_iff (d ds z w) : (z,w) ∈ runs d ds ↔ Record d z w ∧ Complete d (table d w) ds := by
  simp only [runs,List.mem_filter,cases_iff,Bool.and_eq_true,guard_iff,acts_iff,complete_iff]
  exact ⟨fun ⟨c,⟨a,b⟩,u⟩ => ⟨⟨a,c,b⟩,u⟩,fun ⟨g,u⟩ => ⟨g.common,⟨g.journal,g.acts⟩,u⟩⟩

theorem bounds_iff (d ds xs) : xs ∈ bounds d ds ↔ ∃ z w, Record d z w ∧
    Complete d (table d w) ds ∧ lines d ds w=xs := by
  rw [bounds,List.mem_map]
  constructor
  · rintro ⟨⟨z,w⟩,m,q⟩
    obtain ⟨g,b⟩ := (runs_iff ..).mp m
    exact ⟨z,w,g,b,q⟩
  · rintro ⟨z,w,g,b,q⟩
    exact ⟨(z,w),(runs_iff ..).mpr ⟨g,b⟩,q⟩

def Supports (d : Dossier) (w : Version) (a : Series.Entry) (p : Split) (b : Band) :=
  let x := info d w a
  let good := Feasible x.expense b.filed p.lawful x.event.regained
  allowed d w a p b.filed ∧ b.source=x.event.source ∧ b.debtor=x.debtor ∧
    b.creditor=x.creditor ∧ good b.range.low ∧ good b.range.high ∧
    ∀ r, good r → b.range.low≤r ∧ r≤b.range.high

theorem amount_iff (d w a p b) : amount d w a p=some b ↔ Supports d w a p b := by
  cases b with
  | mk j i k f s =>
    simp only [amount,bind,Option.bind_eq_some,pure,Option.some.injEq,
      GiftProposal.Partition.Line.mk.injEq,Supports,← measure_iff,← GiftProposal.Partition.select_iff]
    constructor
    · rintro ⟨n,x,u,y,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨x,rfl,rfl,rfl,y⟩
    · rintro ⟨x,rfl,rfl,rfl,y⟩
      exact ⟨_,x,_,y,rfl,rfl,rfl,rfl,rfl⟩

theorem line_iff (d ds w b) : some b ∈ lines d ds w ↔
    ∃ a ∈ w.plan.course, ∃ p ∈ ds, p.source=Series.origin a ∧ Supports d w a p b := by
  simp only [lines,Joint.collect,List.mem_map,exact,List.mem_filter,beq_iff_eq,amount_iff,and_assoc]

variable {d : Dossier} {z : Integrated.Report} {w : Version}

theorem Record.inTable (a) (m : a ∈ w.plan.course) : info d w a ∈ (table d w).items :=
  List.mem_map.mpr ⟨a,m,rfl⟩

theorem Record.right (g : Record d z w) {a} (h : a ∈ w.plan.course) (i k f r) :
    (info d w a).event.decision=.due i k f r ↔
    ReturnToDebtor.claim (info d w a) d.question.plan.trigger i k f r := by
  obtain ⟨ts,t,e⟩ := (Inbox.graph (whole d) d.packet d.question w.duty (table d w)).mpr
    ⟨z,_,_,_,g.common,rfl⟩
  exact Inbox.debtor_iff t e (Record.inTable a h) i k f r

theorem Record.received (g : Record d z w) {a} (h : a ∈ w.plan.course)
    (p b) (q : Supports d w a p b) (mode : d.question.plan.trigger=.receipt1238) :
    let x := info d w a
    x.direct=0 ∧ x.event.elected=some .repeatRegress ∧
    expense d.book b.source=x.expense ∧ b.filed=x.expense ∧
    b.range.low=b.range.high ∧ p.lawful+ReimbursementCost.repaid d b.source+b.range.high=x.expense := by
  obtain ⟨c,j,_,_,l,u,_⟩ := q
  obtain ⟨_,_,_,pay,returned,_⟩ := g.money _ (Record.inTable a h)
  rcases c with ⟨_,_,⟨i,k,f,r,c⟩,e⟩|⟨other,_⟩
  · obtain ⟨sel,_,zero,_,_,t,_⟩ := (g.right h i k f r).mp c
    rw [mode] at t
    change 0<_ ∧ _ ∧ _ at t
    rw [← e,GiftProposal.Partition.allFiled] at l u
    rw [j,← returned,← pay]
    exact ⟨zero,sel,t.2.1,e.symm,by omega,u⟩
  · rw [mode] at other;contradiction

theorem Record.filed (g : Record d z w) {a} (h : a ∈ w.plan.course)
    (p b) (q : Supports d w a p b) (k : Nat) (f : p.paper=some k) :
    d.question.plan.trigger=.filing1239 ∧
    ∃ u ∈ d.prior.documents, u.key=k ∧ u.filing.amount=b.filed ∧
    u.filing.source=b.source ∧ u.filing.byWhom=d.terms.surety ∧ u.filing.against=d.terms.original ∧
    (info d w a).event.elected=some .repeatRegress ∧ (info d w a).direct=0 ∧
    (info d w a).event.received=expense d.book b.source := by
  obtain ⟨c,j,_⟩ := q
  rcases c with ⟨_,x,_⟩|⟨e,m,u,r,_,t,y⟩
  · rw [f] at x;contradiction
  rw [f] at r
  cases r
  obtain ⟨num,rows,doc,en,_,sel,_⟩ := t
  have i : u ∈ onSource d (info d w a).event.source := by rw [rows];simp
  obtain ⟨mem,src⟩ := List.mem_filter.mp i
  have money := g.money _ (Record.inTable a h)
  exact ⟨e,u,mem,num,y,((beq_iff_eq ..).mp src).trans j.symm,doc.2.2.1,doc.2.2.2.1,sel,en.2.2.2.1,by rw [j];exact money.2.2.2.1⟩
end Dogma.Repeat.Crossed
