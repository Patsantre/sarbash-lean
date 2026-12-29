import Dogma.DatedReturn
import Dogma.MercyLedger
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Ledger
open Mercy.Notice
open Directions.Matter




structure CaseFile where
  f : Deposit.File
  d : Contribution
  xs : Tape
  sale : Sale
  obstacle : Bool
  letter : Forgiveness.File
  limit : Nat
  paid : List (Item Delivery)

def detail (x : CaseFile) : Mercy.Notice.Case :=
  ⟨x.f.debt,x.letter,x.limit,x.paid⟩

def gate (x : CaseFile) (t : Moment) :=
  (strict x.f x.d x.xs t x.sale x.obstacle).any Balance.canDemand

def PriceDue (x : CaseFile) (t : Moment) :=
    Separate x.d x.xs t x.sale ∧ EventKeys.Unique (currentKeys x.d x.xs t x.sale) ∧
    sameSale x.f x.sale=true ∧ Accounted x.f x.d x.xs t (.out .buyer) ∧
    left x.f x.xs t x.sale=false ∧
    (∃ e ∈ payments (part x.xs t), ∃ a ∈ part x.xs t,
      a.time.earlier e.time=true ∧ a.what.move=.title x.sale.land) ∧ x.obstacle=false

theorem gate_iff (x t) : gate x t=true ↔ PriceDue x t := by
  unfold gate PriceDue
  rw [← again]
  cases strict x.f x.d x.xs t x.sale x.obstacle <;> simp [Option.any]

def afterFile (x : CaseFile) (u : Moment) :=
  x.xs.all (fun e => e.time.earlier u)
def separates (x : CaseFile) (t : Moment) :=
  x.sale.refusal.isNone && x.xs.all (fun e => e.time.through t) &&
  EventKeys.distinct (jointKeys x.d x.xs x.letter ++ x.paid.map Item.uid) &&
  decide (0<x.limit ∧ x.limit≤x.f.debt.units) &&
  afterFile x x.letter.message.time && x.letter.message.time.through t &&
  x.letter.delivery.any (fun u => u.through t) &&
  x.letter.mailed.all (fun e => Forgiveness.replies x.f.debt x.letter e && e.time.through t) &&
  x.paid.all fun e => e.time.through t && x.f.debt.direct e && afterFile x e.time &&
    e.time != x.letter.message.time

def settledNotice : Forgiveness.Finding → Bool
  | .pending _ => false
  | _ => true

def report (x : CaseFile) (t : Moment) :=
  if gate x t && separates x t then
    (issue .throughEnd .final (detail x) t t).filter (fun p => settledNotice p.1)
  else none

theorem exactReport (x t f z) :
    report x t=some (f,z) ↔
    PriceDue x t ∧ separates x t=true ∧ Trace.Admissible x.paid ∧
    (∀ e ∈ x.paid, nonoverlap (detail x) e=true) ∧
    readAt .throughEnd x.f.debt x.letter t=some f ∧
    figure (detail x) t (since .final f)=z ∧ settledNotice f=true := by
  have e : report x t=some (f,z) ↔ gate x t=true ∧ separates x t=true ∧
      issue .throughEnd .final (detail x) t t=some (f,z) ∧ settledNotice f=true := by
    unfold report
    cases gate x t <;> cases separates x t <;>
      cases issue .throughEnd .final (detail x) t t <;>
      simp [Option.filter]
    constructor
    · rintro ⟨yes,rfl⟩; exact ⟨rfl,yes⟩
    · rintro ⟨rfl,yes⟩; exact ⟨yes,rfl⟩
  rw [e,gate_iff,calculated]
  simp [detail,Moment.through,and_assoc]

theorem amounts (x t f z) (h : report x t=some (f,z)) :
    z.forgiven+z.received+z.stillDue=x.f.debt.units ∧
    z.received+z.excess=volume x.f.debt t x.paid ∧
    (z.stillDue=0 ∨ z.excess=0) := by
  obtain ⟨_,_,_,_,_,r,_⟩ := (exactReport ..).mp h
  unfold figure at r
  split at r
  · exact ((arithmetic ..).mp r).2.2.2
  · split at r <;> exact ((arithmetic ..).mp r).2.2.2
end Dogma.Deposit.Returned.Ledger
