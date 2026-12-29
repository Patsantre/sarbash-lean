import Dogma.SecondaryBatchChoice
import Dogma.SecondaryOpposition


set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch.Answer
open Opposition

structure Reply where
  q : Opposition.Request
  prior : Option Statement
  plea : Option Statement
  review : Moment
  complete : Dogma.Evidence
  deriving Repr, DecidableEq

def priorPrice (p : Payment) (d : Lot) (s : Reply) :=
  if s.prior.isSome then d.lower else p.x.file.relation.debt.units

def earlierRight (p : Payment) (d : Lot) : Objection :=
  let b := p.x.file.relation.debt
  ⟨d.report.uid,b.debtor,b.creditor,b.deal,b.key,p.x.demand.uid,d.report.what.defenceAtCall⟩

def presented (p : Payment) (d : Lot) (s : Reply) (w : Statement) :=
  tells p.x d w p.x.file.relation.additional s.q.bill.uid &&
  s.q.bill.time.earlier w.time && w.time.through s.review

def Raised (p : Payment) (d : Lot) (s : Reply) (w : Statement) :=
  Identified p.x d w p.x.file.relation.additional s.q.bill.uid ∧
  s.q.bill.time.earlier w.time=true ∧ w.time.through s.review=true

theorem directed (p d s w) : presented p d s w=true ↔ Raised p d s w := by
  simp [presented,Raised,delivered,and_assoc]

def times (d : Lot) (s : Reply) :=
  [d.supply.time,d.report.time,s.q.bill.time] ++
  (s.prior.map Item.time).toList ++ (s.plea.map Item.time).toList

def events (d : Lot) (s : Reply) :=
  [d.supply.uid,d.report.uid,s.q.bill.uid] ++ EventKeys.opt s.prior ++ EventKeys.opt s.plea

def records (p : Payment) (a : Notice.File) (d : Lot) (s : Reply) :=
  s.complete==.yes && certified p.x d && d.report.time.through s.review &&
  s.q.bill.time.through s.review &&
  s.prior.all (fun w => changePrice p.x d w p.actual.time) &&
  s.plea.all (presented p d s) &&
  Notice.fits p.x (Notice.seen a s.review) &&
  fresh p.x (p.actual::p.before) (Notice.seen a s.review) (times d s) (events d s)

def Recorded (p : Payment) (a : Notice.File) (d : Lot) (s : Reply) :=
  s.complete=.yes ∧ Defence p.x d ∧ d.report.time.through s.review=true ∧
  s.q.bill.time.through s.review=true ∧
  (∀ w,s.prior=some w → Exercised p.x d w p.actual.time) ∧
  (∀ w,s.plea=some w → Raised p d s w) ∧
  Notice.Attributed p.x (Notice.seen a s.review) ∧
  Free p.x (p.actual::p.before) (Notice.seen a s.review) (times d s) (events d s)

theorem history (p a d s) : records p a d s=true ↔ Recorded p a d s := by
  cases k : s.prior <;> cases l : s.plea <;>
    simp [records,Recorded,supported,k,l,Option.all,exercised,directed,Notice.linked,separate,and_assoc]

def retained (d : Lot) (f : Flow) := d.lower-(f.old+f.before)
def facts (d : Lot) (s : Reply) (f : Flow) : Warning.Evidence :=
  ⟨true,retained d f,s.prior.isSome,s.plea.isSome⟩


def portion (p : Payment) (f : Flow) :=
  (resized p f.used).actual

def resolve (p : Payment) (a : Notice.File) (d : Lot) (s : Reply) (f : Flow)
    (allowed : Dogma.Evidence) :=
  Warning.compute (Notice.relation p.x (Notice.seen a p.cut)) (portion p f) .recourse
    (allowed==.yes) (facts d s f)

def decideBill (v : Warning.Horizon) (p : Payment) (a : Notice.File) (d : Lot) (s : Reply) := do
  let f ← ledger p (priorPrice p d s)
  if records p a d s=true ∧ s.q.bill.what.amount=f.used then
    let right ← rule v p a f s.q (earlierRight p d)
    some (f,resolve p a d s f right)
  else none

theorem decision (v p a d s f z) : decideBill v p a d s=some (f,z) ↔
    ledger p (priorPrice p d s)=some f ∧ Recorded p a d s ∧ s.q.bill.what.amount=f.used ∧
    ∃ e,rule v p a f s.q (earlierRight p d)=some e ∧ z=resolve p a d s f e := by
  cases k : ledger p (priorPrice p d s) with
  | none => simp [decideBill,k]
  | some t =>
    simp only [decideBill,k,bind,Option.bind,Bool.and_eq_true,history,beq_iff_eq,
      Option.some.injEq]
    split
    · next h =>
      constructor
      · cases g : rule v p a t s.q (earlierRight p d) with
        | none => exact fun x => by contradiction
        | some r =>
          intro e
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact ⟨rfl,(history ..).mp h.1,h.2,r,g,rfl⟩
      · rintro ⟨rfl,_,_,e,g,rfl⟩
        rw [g]
    next h =>
      exact ⟨fun j => by contradiction,by rintro ⟨rfl,i,g,_⟩; exact (h ⟨(history ..).mpr i,g⟩).elim⟩


end Dogma.Secondary.Triangle.Batch.Answer
