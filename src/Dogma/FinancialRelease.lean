import Dogma.AstreinteCases
import Dogma.AcceptanceCases


set_option autoImplicit false
namespace Dogma.Redress.Release
inductive Reading where | both | economic | paymentOfEach deriving DecidableEq, Repr
inductive Direction where | joined | distinct deriving DecidableEq, Repr
inductive Rule where | usual | keep | replace deriving DecidableEq, Repr
structure Ledger where
  fine : Nat
  separateLoss : Nat
  forFine : Nat
  forLoss : Nat
  deriving DecidableEq, Repr
def account (v : Direction) (x : Ledger) :=
  let p := x.fine-x.forFine
  let d := x.separateLoss-x.forLoss
  match v with
  | .distinct => (p,d)
  | .joined =>
    let remain := x.fine+x.separateLoss-(x.forFine+x.forLoss)
    (min remain p,remain-p)

theorem joined (x) :
    let (p,d) := account .joined x
    p+d=x.fine+x.separateLoss-(x.forFine+x.forLoss) ∧
    p≤x.fine-x.forFine ∧ d≤x.separateLoss-x.forLoss := by
  simp [account]
  omega

theorem paid (v x) :
    account v x=(0,0) ↔
      (v=.joined ∧ x.fine+x.separateLoss≤x.forFine+x.forLoss) ∨
      (v=.distinct ∧ x.fine≤x.forFine ∧ x.separateLoss≤x.forLoss) := by
  cases v <;> simp [account] <;> omega

def whole (r : Reading) (v : Direction) (x : Ledger) :=
  match r with
  | .both => decide (0<x.fine+x.separateLoss) && account v x==(0,0)
  | .economic => decide (0<x.separateLoss) && decide ((account v x).2=0)
  | .paymentOfEach => decide (0<x.forFine) && decide (0<x.forLoss) &&
      decide (0<x.fine+x.separateLoss) && account v x==(0,0)
theorem economic_iff (v x) : whole .economic v x=true ↔
    0<x.separateLoss ∧ x.separateLoss ≤ x.forLoss +
      (if v=.joined then x.forFine-x.fine else 0) := by
  cases v <;> simp [whole,account] <;> omega
def ordinary (r : Rule) (i : Incident) (b : Bond) :=
  i.debt.deal==b.deal && i.debt.debtor==b.debtor && i.debt.creditor==b.creditor &&
    (r==Rule.replace || (r==Rule.usual && i.debt==b && i.kind==Breach.missing))

structure File where
  main : Bond
  incident : Incident
  arrangement : Rule
  fineId : Key
  lossId : Key
  currency : Key
  fine : Nat
  separateLoss : Nat
  coverage : Evidence
  deriving DecidableEq, Repr
def component (x : File) (k n : Nat) : Bond :=
  {x.main with key:=k,object:=.money x.currency,conduct:=.doAct,units:=n}
def ledger (x : File) (t : Moment) (es : List (Item Delivery)) :=
  let ys := es.filter fun e => x.incident.event.through e.time
  Ledger.mk x.fine x.separateLoss (volume (component x x.fineId x.fine) t ys)
    (volume (component x x.lossId x.separateLoss) t ys)
def valid (x : File) (t : Moment) (es : List (Item Delivery)) :=
  x.incident.event.through t && x.incident.kind != Breach.none &&
    x.fineId != x.lossId && x.main.key != x.fineId && x.main.key != x.lossId && Trace.ordered es &&
    decide (x.incident.debt.deal=x.main.deal →
      (x.incident.debt.key=x.main.key → x.incident.debt=x.main) ∧
      x.incident.debt.key≠x.fineId ∧ x.incident.debt.key≠x.lossId)
def released (r : Reading) (v : Direction) (x : File) (t : Moment) (es : List (Item Delivery)) :=
  let yes := ordinary x.arrangement x.incident x.main && whole r v (ledger x t es)
  if valid x t es then Evidence.conclude x.coverage.options fun ok => yes && ok
  else Evidence.conflict

def Permitted (x : File) (t : Moment) (es : List (Item Delivery)) :=
  x.incident.event.through t=true ∧ x.incident.kind≠.none ∧
  x.fineId≠x.lossId ∧ x.main.key≠x.fineId ∧ x.main.key≠x.lossId ∧ Trace.Admissible es ∧
  (x.incident.debt.deal=x.main.deal →
    (x.incident.debt.key=x.main.key → x.incident.debt=x.main) ∧
    x.incident.debt.key≠x.fineId ∧ x.incident.debt.key≠x.lossId)

theorem valid_iff (x t es) : valid x t es=true ↔ Permitted x t es := by
  by_cases a : x.incident.debt.deal=x.main.deal <;>
    by_cases b : x.incident.debt.key=x.main.key <;>
      simp [valid,Permitted,Trace.ordered_iff,and_assoc,a,b]

theorem versions (r v x t es z) :
    (released r v x t es).allows z=true ↔ Permitted x t es ∧
    ∃ b, x.coverage.allows b=true ∧
      (ordinary x.arrangement x.incident x.main && whole r v (ledger x t es) && b)=z := by
  cases h : valid x t es with
  | false => simp [released,← valid_iff,h,Evidence.allows]
  | true => simp [released,← valid_iff,h,Evidence.conclude_iff,Evidence.option_iff]

theorem positive (r v x t es) :
    (released r v x t es).allows true=true ↔ Permitted x t es ∧
      x.coverage.allows true=true ∧ ordinary x.arrangement x.incident x.main=true ∧
      whole r v (ledger x t es)=true := by
  rw [versions]
  simp only [Bool.and_eq_true,and_assoc]
  constructor
  · rintro ⟨k,b,a,u,w,rfl⟩; exact ⟨k,a,u,w⟩
  · rintro ⟨k,a,u,w⟩; exact ⟨k,true,a,u,w,rfl⟩

theorem usualDebt (r v x t es) (usual : x.arrangement=.usual)
    (yes : (released r v x t es).allows true=true) :
    x.incident.debt=x.main ∧ x.incident.kind=.missing := by
  have h := ((positive ..).mp yes).2.2.1
  simp [ordinary,usual,and_assoc] at h
  exact h.2.2.2

theorem notEnough (r v x t es) (usual : x.arrangement=.usual)
    (deficient : x.incident.kind≠.missing) :
    (released r v x t es).allows true=false := by
  cases h : (released r v x t es).allows true with
  | false => rfl
  | true =>
    have k := (positive ..).mp h
    simp [ordinary,usual,deficient] at k

theorem single (x : File) (t : Moment) (xs : List (Item Delivery))
    (h : Permitted x t xs) (p : Item Delivery) :
    ¬ (Qualifies (component x x.fineId x.fine) p ∧
       Qualifies (component x x.lossId x.separateLoss) p) := by
  simp [Qualifies,component]
  intro _ a _ _ _ b
  exact False.elim (h.2.2.1 (a.symm.trans b))

end Dogma.Redress.Release
