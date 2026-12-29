import Dogma.DamagesTests
import Dogma.DepositCases
import Dogma.ReserveInterest


set_option autoImplicit false
namespace Dogma.Overdue
open Dogma.Interest (Schedule)
inductive Cause where
  | retention | evasion | received | saved | other (kind : Key)
  deriving Repr, DecidableEq
inductive View where | possession | presumed deriving Repr, DecidableEq
structure Basis where
  debt : Bond
  cause : Cause
  first : Option Nat
  established : Evidence
  cash : Nat
  gain : Nat
  borrowed : Nat
  deriving Repr, DecidableEq

def available (v : View) (c : Basis) :=
  Foreign.money c.debt.object && c.debt.conduct==Mode.doAct && decide (0<c.debt.units) &&
    c.debt.debtor != c.debt.creditor && (v==.presumed || decide (c.debt.units≤c.cash))

def begins (v : View) (c : Basis) :=
  if available v c && c.established==.yes then c.first else none
theorem grounds (v c d) : begins v c=some d ↔
    (∃ k, c.debt.object=.money k) ∧ c.debt.conduct=.doAct ∧ 0<c.debt.units ∧
    c.debt.debtor≠c.debt.creditor ∧ (v=.presumed ∨ c.debt.units≤c.cash) ∧
    c.established=.yes ∧ c.first=some d := by
  rw [begins,Defects.if_result]
  simp [available,Foreign.money_iff,and_assoc]
theorem proxy (c : Basis) (n x y) :
    begins .presumed {c with cash:=n,gain:=x,borrowed:=y}=begins .presumed c := by
  simp [begins,available]
theorem literal (c d) :
    (begins .presumed c=some d ∧ begins .possession c=none) ↔
      begins .presumed c=some d ∧ c.cash<c.debt.units := by
  by_cases h : c.cash<c.debt.units
  · simp [begins,available,h,Nat.not_le.mpr h]
  have e : begins .possession c=begins .presumed c := by
    simp [begins,available,Nat.le_of_not_gt h]
  rw [e]
  simp [h]; intro p; simp [p]

inductive Origin where | law | act | agreement deriving Repr, DecidableEq
structure Limit where
  source : Origin
  lastDay : Nat
  deriving Repr, DecidableEq
def shortened (v : Injury.Reading) (x : Option Limit) (day : Nat) :=
  x.any fun l => decide (l.lastDay<day) && (l.source != Origin.act || v==.quotation)
theorem earlier (v x d) : shortened v x d=true ↔
    ∃ l, x=some l ∧ l.lastDay<d ∧ (l.source≠.act ∨ v=.quotation) := by
  cases x <;> simp [shortened,Option.any,and_assoc]

structure Book where
  reason : Basis
  payments : List (Item Delivery)
  complete : Nat
  limit : Option Limit
  deriving Repr, DecidableEq

def firstDay (l : Book) (d : Nat) :=
  (l.payments.filter fun x => decide (x.time.day<d))
def delivered (l : Book) (d : Nat) :=
  volume l.reason.debt ⟨d,0⟩ (firstDay l d)
def openAmount (l : Book) (d : Nat) := l.reason.debt.units-delivered l d
def active (v : Injury.Reading) (l : Book) (first d : Nat) :=
  decide (first≤d) && !shortened v l.limit d
def capital (v : Injury.Reading) (l : Book) (burden : Nat → Evidence) : Schedule :=
  fun d => do
    let w ← begins .presumed l.reason
    if !(Trace.ordered l.payments && decide (d≤l.complete)) then none
    else if !(active v l w d) || openAmount l d==0 then some 0
    else match burden d with
    | .no => some 0
    | .yes => some (openAmount l d)
    | _ => none

theorem applies (v) (l : Book) (r d n) (p : 0<n) :
    capital v l r d=some n ↔ ∃ start, begins .presumed l.reason=some start ∧
      Trace.Admissible l.payments ∧ d≤l.complete ∧ start≤d ∧ shortened v l.limit d=false ∧
      r d=.yes ∧ ∃ paid, Received l.reason.debt ⟨d,0⟩ (firstDay l d) paid ∧
        l.reason.debt.units-paid=n := by
  simp only [capital,bind,Option.bind_eq_some,← Trace.ordered_iff,← received_iff,
    delivered,firstDay,active]
  apply exists_congr
  intro s
  simp only [exists_eq_left']
  apply and_congr_right
  intro _
  by_cases a : Trace.ordered l.payments=true <;> by_cases b : d≤l.complete <;>
    by_cases h : s≤d <;> by_cases c : shortened v l.limit d=true <;>
    simp [a,b,h,c,openAmount,delivered,firstDay,Ne.symm (Nat.ne_of_gt p)]
  cases r d <;> simp [Ne.symm (Nat.ne_of_gt p)]
  split <;> rename_i h <;> simp [h]

def dayBefore (b : Bond) (e : Item Delivery) (d : Nat) :=
  delivered ⟨⟨b,.retention,some 1,.yes,0,0,0⟩,[e],d,none⟩ d
theorem settlement (b e d) (h : Qualifies b e) :
    dayBefore b e d=if e.time.day<d then e.what.units else 0 := by
  by_cases p : e.time.day<d
  · have t : e.time.through ⟨d,0⟩=true := (Moment.through_iff ..).mpr (.inl p)
    simp [dayBefore,delivered,firstDay,volume,p,t,(direct_iff ..).mpr h]
  simp [dayBefore,delivered,firstDay,p,volume]
end Dogma.Overdue
