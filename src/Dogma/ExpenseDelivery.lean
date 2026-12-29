import Dogma.ReplacementTotals



set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
open Billing (Invoice Cost)

inductive SubjectOf where
  | rental (tool : Key)
  | freight (cargo : Key)
  deriving Repr, DecidableEq


structure Service where
  invoice : Key
  job : Key
  supplier : Person
  forWhom : Person
  object : SubjectOf
  accepted : Evidence
  deriving Repr, DecidableEq

structure Proof where
  original : Item Invoice
  ordered : SubjectOf
  act : Item Service
  deriving Repr, DecidableEq

def confirmsBill (x : File) (i : Item Invoice) (p : Proof) :=
  let e := p.act
  let u := e.what
  x.order.j.way == .self && !i.what.materials && p.original == i &&
    e.deal==i.deal && u.invoice==i.uid && u.job==x.order.j.key &&
    u.supplier==i.what.supplier && u.forWhom==x.order.j.orderedBy &&
    u.object==p.ordered && u.accepted==.yes &&
    i.time.through e.time && e.time.inside x.order.j.start x.finish.time

def Confirms (x : File) (i : Item Invoice) (p : Proof) :=
  let e := p.act
  let u := e.what
  x.order.j.way = .self ∧ i.what.materials=false ∧ p.original=i ∧
    e.deal=i.deal ∧ u.invoice=i.uid ∧ u.job=x.order.j.key ∧
    u.supplier=i.what.supplier ∧ u.forWhom=x.order.j.orderedBy ∧
    u.object=p.ordered ∧ u.accepted=.yes ∧
    i.time.through e.time=true ∧ x.order.j.start.through e.time=true ∧
    e.time.through x.finish.time=true

theorem confirms (x i p) : confirmsBill x i p=true ↔ Confirms x i p := by
  simp only [confirmsBill,Confirms,Moment.inside,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

theorem distinct {x i p} (h : Confirms x i p) :
    p.act.what.object=p.ordered ∧ p.act.what.invoice=i.uid ∧
    p.act.what.supplier=i.what.supplier ∧ p.act.what.forWhom=x.order.j.orderedBy := by
  obtain ⟨_,_,_,_,a,_,b,c,d,_⟩ := h
  exact ⟨d,a,b,c⟩



theorem rental {x i p k} (h : Confirms x i p) (u : p.ordered=.rental k) :
    p.act.what.object=.rental k ∧ Rental x i ⟨i,k,p.act.what.forWhom,p.act.time⟩ := by
  obtain ⟨a,b,_,_,_,_,_,c,d,_,_,e,f⟩ := h
  exact ⟨d.trans u,a,b,rfl,c,e,f⟩

def valid (x : File) (ps : List Proof) :=
  x.order.j.way == .self &&
    EventKeys.distinct (ps.map fun p => p.original.uid) &&
    EventKeys.distinct (ps.map fun p => p.act.uid) &&
    ps.all fun p => decide (p.act.uid ∉ x.events) && x.bills.any (fun i => confirmsBill x i p)

def Valid (x : File) (ps : List Proof) :=
  x.order.j.way = .self ∧ EventKeys.Unique (ps.map fun p => p.original.uid) ∧
    EventKeys.Unique (ps.map fun p => p.act.uid) ∧
    ∀ p ∈ ps, p.act.uid ∉ x.events ∧ ∃ i ∈ x.bills, Confirms x i p

theorem valid_iff (x ps) : valid x ps=true ↔ Valid x ps := by
  simp only [valid,Valid,Bool.and_eq_true,beq_iff_eq,EventKeys.distinct_iff,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,confirms,and_assoc]

inductive Timing where
  | later
  | atStart
  deriving Repr, DecidableEq

def onTime (v : Timing) (s t : Moment) :=
  s.earlier t || (v == .atStart && s == t)

theorem time_iff (v s t) : onTime v s t=true ↔
    s.earlier t=true ∨ v=.atStart ∧ s=t := by
  simp [onTime]

def charge (v : Timing) (x : File) (ps : List Proof) (i : Item Invoice) :=
  let k := x.order
  let b := i.what
  let j := k.j
  i.uid != k.opening.uid && i.deal == k.opening.deal && onTime v k.opening.time i.time &&
    i.time.through x.assessed && b.job == j.key && b.key != j.key && b.charged == j.orderedBy &&
    b.supplier != j.orderedBy && b.supplier != k.c.q.debt.debtor && b.item == j.item &&
    b.currency == j.currency && decide (0 < b.amount) && b.binding && b.causal &&
    (b.materials || ps.any (confirmsBill x i))

def Ground (v : Timing) (x : File) (ps : List Proof) (i : Item Invoice) :=
  let k := x.order
  let b := i.what
  let j := k.j
  i.uid ≠ k.opening.uid ∧ i.deal = k.opening.deal ∧
    (k.opening.time.earlier i.time=true ∨ v=.atStart ∧ k.opening.time=i.time) ∧
    i.time.through x.assessed = true ∧ b.job = j.key ∧ b.key ≠ j.key ∧ b.charged = j.orderedBy ∧
    b.supplier ≠ j.orderedBy ∧ b.supplier ≠ k.c.q.debt.debtor ∧ b.item = j.item ∧
    b.currency = j.currency ∧ 0 < b.amount ∧ b.binding = true ∧ b.causal = true ∧
    (b.materials = true ∨ ∃ p ∈ ps, Confirms x i p)

theorem charge_iff (v x ps i) : charge v x ps i = true ↔ Ground v x ps i := by
  simp [charge,Ground,time_iff,List.any_eq_true,confirms,and_assoc]

theorem oldBasis (x : File) (i) (h : x.order.j.way=.self) :
    charge .later x [] i=basis x [] i := by
  simp [charge,basis,onTime,h,show (Timing.later == Timing.atStart)=false from rfl]

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
