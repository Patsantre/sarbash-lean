import Dogma.InterestWindow


set_option autoImplicit false
namespace Dogma.Overdue.Period.Damage
open Redress (Loss Incident)
open Overlap (both LossView)
structure Proof where
  origin : Bond
  stamp : Moment
  finding : Key
  loss : Loss
  known : Moment
  deriving Repr, DecidableEq

def event (c : Case) : Incident := ⟨c.book.reason.debt,c.start,.missing⟩
def proved (c : Case) (p : Proof) :=
  p.origin==c.book.reason.debt && p.stamp==c.start && p.finding==c.fact.decision &&
  p.origin.object==Object.money p.loss.currency && p.loss.id != p.origin.key &&
  p.loss.atTime.through p.known && p.known.through c.asOf && decide (p.loss.atTime.day≤c.throughDay) &&
  Redress.relevant (event c) c.asOf p.loss

theorem necessary (c p) : proved c p=true ↔
    p.origin=c.book.reason.debt ∧ p.stamp=c.start ∧ p.finding=c.fact.decision ∧
    p.origin.object=.money p.loss.currency ∧ p.loss.id≠p.origin.key ∧
    p.loss.atTime.through p.known=true ∧ p.known.through c.asOf=true ∧
    p.loss.atTime.day≤c.throughDay ∧ Redress.Interest (event c) c.asOf p.loss := by
  simp only [proved,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    Redress.relevant_iff,and_assoc]

def admitted (c : Case) (p : Option Proof) :=
  (p.filter (proved c)).map fun x => x.loss.units

structure Result where
  interest : Nat
  supplement : Option Nat
  deriving DecidableEq, Repr

def applyRule (v : LossView) (i : Nat) : Option Nat → Result
  | none => ⟨i,none⟩
  | some n => ⟨(both v i n).1,some (both v i n).2⟩

def recover (v : LossView) (c : Case) (u f y w p) :=
  (bill .quotation c u f y w).map fun i => applyRule v i (admitted c p)

theorem accounted (c u f y w p i x) :
    recover .offset c u f y w p=some ⟨i,some x⟩ ↔
    bill .quotation c u f y w=some i ∧ ∃ z, p=some z ∧ proved c z=true ∧ z.loss.units-i=x := by
  unfold recover
  cases p with
  | none => simp [admitted,Option.filter,applyRule]
  | some z =>
    cases h : proved c z <;> simp [admitted,Option.filter,h,applyRule,both]
    exact ⟨fun ⟨_,j,rfl,l⟩ => ⟨j,l⟩,fun ⟨j,l⟩ => ⟨_,j,rfl,l⟩⟩

theorem unsupported (v c u f y w p i) :
    recover v c u f y w p=some ⟨i,none⟩ ↔
      bill .quotation c u f y w=some i ∧ ¬∃ z, p=some z ∧ proved c z=true := by
  cases p with
  | none => simp [recover,admitted,Option.filter,applyRule]
  | some z =>
    cases h : proved c z <;> simp [recover,admitted,Option.filter,h,applyRule]

theorem positive (c u f y w p i x) (h : recover .offset c u f y w p=some ⟨i,some x⟩) :
    ∃ z, p=some z ∧ proved c z=true ∧ (0<x ↔ i<z.loss.units) ∧
    i+x=max i z.loss.units ∧
    (recover .cap c u f y w p=recover .offset c u f y w p ↔ i≤z.loss.units) ∧
    (recover .punitive c u f y w p=recover .offset c u f y w p ↔ i=0) := by
  obtain ⟨k,z,rfl,m,d⟩ := (accounted ..).mp h
  have a : 0<z.loss.units := ((necessary ..).mp m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨z,rfl,m,by omega,by omega,?_⟩
  simp [recover,k,admitted,Option.filter,m,applyRule,both]
  omega
end Dogma.Overdue.Period.Damage
