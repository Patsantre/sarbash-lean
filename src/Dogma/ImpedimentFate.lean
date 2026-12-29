import Dogma.Impediment
set_option autoImplicit false
namespace Dogma.Impediment

inductive Reading where | oldEnds | tieRemains
  deriving Repr, DecidableEq

inductive Fate where | never | ordinary | ended | noPerformance
  deriving Repr, DecidableEq



structure Origin where
  b : Bond
  formed : Moment
  initial : Scenario
  deriving Repr, DecidableEq

structure Loss where
  b : Bond
  when : Moment
  occurred : Bool
  routes : Scenario
  deriving Repr, DecidableEq

structure Risk where
  debtor : Bool
  faultByCreditor : Bool
  separateCreditor : Bool
  deriving Repr, DecidableEq
def Risk.creditor (x : Risk) := x.faultByCreditor || x.separateCreditor

def later (a : Origin) (e : Loss) (t : Moment) :=
  e.b==a.b && e.occurred && a.formed.earlier e.when && e.when.through t && blocked e.routes

def Later (a : Origin) (e : Loss) (t : Moment) :=
  e.b=a.b ∧ e.occurred=true ∧ a.formed.earlier e.when=true ∧ e.when.through t=true ∧
  e.routes.self=false ∧ e.routes.carrier=false ∧ e.routes.permanent=true

theorem afterwards (a e t) :
    later a e t=true ↔ Later a e t := by
  simp only [later,Later,Bool.and_eq_true,beq_iff_eq,obstacle,and_assoc]

def settleLoss (r : Reading) (x : Risk) :=
  if r== .tieRemains && (x.debtor || x.creditor) then Fate.noPerformance else .ended

def decideAt (r : Reading) (a : Origin) (e : Loss) (t : Moment) (x : Risk) :=
  if !a.formed.through t then none else
  if blocked a.initial then some Fate.never else
  if later a e t then some (settleLoss r x) else some .ordinary

def Main (a : Origin) (t : Moment) := a.formed.through t=true ∧ blocked a.initial=false

theorem prior (r a e t x) :
    decideAt r a e t x=some .never ↔ a.formed.through t=true ∧ blocked a.initial=true := by
  cases d : a.formed.through t <;> cases g : blocked a.initial <;>
    cases k : later a e t <;> simp [decideAt,d,g,k,settleLoss]
  split <;> simp

theorem remains (r a e t x) :
    decideAt r a e t x=some .ordinary ↔ Main a t ∧ ¬Later a e t := by
  rw [←afterwards]
  cases d : a.formed.through t <;> cases g : blocked a.initial <;>
    cases k : later a e t <;> simp [decideAt,Main,d,g,k,settleLoss]
  split <;> simp

theorem ended (r a e t x) :
    decideAt r a e t x=some .ended ↔ Main a t ∧ Later a e t ∧
      (r=.oldEnds ∨ x.debtor=false ∧ x.creditor=false) := by
  rw [←afterwards]
  cases d : a.formed.through t <;> cases g : blocked a.initial <;>
    cases k : later a e t <;> simp [decideAt,Main,d,g,k,settleLoss]
  cases r <;> cases x.debtor <;> cases x.creditor <;> decide

theorem withoutPerformance (r a e t x) :
    decideAt r a e t x=some .noPerformance ↔ Main a t ∧ Later a e t ∧
      r=.tieRemains ∧ (x.debtor=true ∨ x.creditor=true) := by
  rw [←afterwards]
  cases d : a.formed.through t <;> cases g : blocked a.initial <;>
    cases k : later a e t <;> simp [decideAt,Main,d,g,k,settleLoss]
  cases x.debtor <;> cases x.creditor <;> simp

theorem contrast (a e t x) :
    decideAt .oldEnds a e t x≠decideAt .tieRemains a e t x ↔
      Main a t ∧ Later a e t ∧ (x.debtor=true ∨ x.creditor=true) := by
  rw [←afterwards]
  cases d : a.formed.through t <;> cases g : blocked a.initial <;>
    cases k : later a e t <;> simp [decideAt,Main,d,g,k,settleLoss]
  cases x.debtor <;> cases x.creditor <;> decide



def specific (r : Reading) (a : Origin) (e : Loss) (t : Moment) (x : Risk) :=
  if decideAt r a e t x=some .ordinary then a.b.units else 0

theorem natural (r a e t x) (u : 0<a.b.units) :
    0<specific r a e t x ↔ Main a t ∧ ¬Later a e t := by
  rw [←remains r _ _ _ x]
  unfold specific;split <;> simp_all


open Redress.Delay
def casualty (e : Loss) (i : Nat) (random : Bool) : Casualty :=
  ⟨e.b,i,e.when,random,blocked e.routes⟩

def fromDelay (e : Loss) (i : Nat) (random : Bool) (u : Onset) (c : Calendar)
    (a : Redress.Fault.File) (t : Moment) :=
  e.occurred && shifted .exclusion u c a t (casualty e i random)

theorem allTime (e i h u c a t) :
    fromDelay e i h u c a t=true ↔
    e.occurred=true ∧ c.debt=a.breach.debt ∧ a.breach.kind=.missing ∧ c.debt.debtor≠c.debt.creditor ∧
    e.b=c.debt ∧ e.when.through t=true ∧ h=true ∧ blocked e.routes=true ∧
    paused c i e.when=false ∧ (a.breach.event.earlier e.when=true ∧
      ∀ m,a.breach.event.through m=true → m.earlier e.when=true → lateDebt c i m=true) ∧
    (u=.late ∨ lateDebt c i a.breach.event=true ∧
       Redress.Fault.liable (Redress.Fault.resolve .business .text a t)=.yes) := by
  rw [fromDelay,Bool.and_eq_true,shifts];rfl
end Dogma.Impediment
