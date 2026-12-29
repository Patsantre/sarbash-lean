import Dogma.OffsetClock
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Revision Integrated Register

namespace Ledger
open Life.Ledger Compare.B

def sum : List (Obligations.Surety.Moment × Nat) → Nat
  | [] => 0
  | (_,k)::xs => k+sum xs

theorem received (l : Life.Ledger.Line) :
    l.cash=min l.prior l.cash+l.excess ∧
    l.credited=min l.prior l.cash+l.offset := by
  cases q : l.flow <;>
    simp [Life.Ledger.Line.cash,Life.Ledger.Line.excess,Life.Ledger.Line.credited,
      Life.Ledger.Line.received,Life.Ledger.Line.offset,q,Life.Money] <;> omega

theorem fold (ls : List Life.Ledger.Line) (acc : List (Obligations.Surety.Moment × Nat)) :
    total Life.Ledger.Line.cash ls+sum acc =
      sum (ls.foldl dateLine acc)+total Life.Ledger.Line.excess ls ∧
    total Life.Ledger.Line.credited ls+sum acc =
      sum (ls.foldl dateLine acc)+total Life.Ledger.Line.offset ls := by
  induction ls generalizing acc with
  | nil => simp [total]
  | cons l ls ih =>
    have one : sum (dateLine acc l)=min l.prior l.cash + sum acc := by
      unfold dateLine push
      split
      · rfl
      · omega
    obtain ⟨a,b⟩ := received l
    obtain ⟨c,d⟩ := ih (dateLine acc l)
    simp only [List.foldl,total,Life.Money] at *
    omega

def values (v : Totals) :=
  (v.left,sum v.dated+v.excess,v.applied-sum v.dated,v.excess)

theorem accounts (b : Book) :
    values (readZ b)=(b.remaining,b.cash,b.offset,b.excess) := by
  obtain ⟨a,h⟩ := fold b.entries []
  simp only [values,readZ,Book.credited,Book.cash,Book.offset,Book.excess,
    Prod.mk.injEq,sum,Life.Money] at a h ⊢
  exact ⟨trivial,by omega,by omega,trivial⟩

theorem prior_iff (t d v) :
    oldDay t d=some v ↔
      (∃ z, Integrated.evaluate (old t d) journal=.ok z) ∧
      v=values (totals (history t d).raw.terms (Life.visible (history t d).raw)) := by
  cases h : Integrated.evaluate (old t d) journal with
  | error => simp [oldDay,h,Except.toOption]
  | ok z =>
    have good : Life.Model.evaluate (history t d)=.ok z.answer.principal :=
      (Integrated.principal h).1
    have eq := (evaluated_totals good).2.2.2
    simp [oldDay,h,Except.toOption,←eq,accounts,eq_comm]

end Ledger
end Dogma.Offset.Clock
