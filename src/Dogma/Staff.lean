import Dogma.WrongPay
import Dogma.Defects
import Dogma.AssumptionTests
set_option autoImplicit false
namespace Dogma.Redress.Actors

inductive Destination where
  | absent | needFact | needLaw | conflict | party (id : Person) deriving DecidableEq, Repr

def hinge (a b : Evidence) :=
  if a==.conflict || b==.conflict then Evidence.conflict
  else if a==.no || b==.no then .no
  else if a==.yes && b==.yes then .yes else .unknown

theorem verified (a b) : hinge a b=.yes ↔ a=.yes ∧ b=.yes := by
  cases a <;> cases b <;> decide

structure Action where
  key : Key
  office : Actor.Employment
  happened : Item Delivery
  status : Evidence
  atWork : Evidence
  caused : Evidence
  deriving DecidableEq, Repr




def substantial (b : Bond) := b.conduct==Mode.abstain || decide (0<b.units)

theorem substantial_iff (b) : substantial b=true ↔ b.conduct=.abstain ∨ 0<b.units := by
  simp [substantial]

def applies (b : Bond) (a : Action) :=
  Actor.inService a.office b a.happened && substantial b

def imputed (b : Bond) (a : Action) :=
  if applies b a then hinge a.status a.atWork else .no
def results (i : Incident) (a : Action) :=
  if a.happened.time.through i.event && i.kind != Breach.none && applies i.debt a
  then hinge (imputed i.debt a) a.caused else .no

theorem act (b a) : imputed b a=.yes ↔ Actor.Service a.office b a.happened ∧
    substantial b=true ∧ a.status=.yes ∧ a.atWork=.yes := by
  have law (x : Bool) (u : Evidence) : (if x then u else Evidence.no)=.yes ↔ x=true ∧ u=.yes := by
    cases x <;> simp
  unfold imputed
  rw [law,verified]
  rw [applies,Bool.and_eq_true,Actor.service_iff,and_assoc]

theorem twoViews (b : Bond) (a : Action) (s : a.status=.yes) (w : a.atWork=.yes)
    (valid : substantial b=true) (h : a.happened.what.giver≠b.debtor) :
    imputed b a=.yes ↔ Actor.actor [a.office] b a.happened=b.debtor := by
  simp [act,Actor.own_act,s,w,h,valid]

theorem damage (i a) : results i a=.yes ↔
    imputed i.debt a=.yes ∧ a.happened.time.through i.event=true ∧ i.kind≠.none ∧ a.caused=.yes := by
  by_cases q : applies i.debt a=true <;>
    cases u : a.happened.time.through i.event <;> by_cases g : i.kind=.none <;>
    simp [results,q,u,g,verified,imputed,and_assoc]

def worker (i : Incident) (a : Action) :=
  match results i a with
  | .yes => Destination.party i.debt.debtor
  | .unknown => .needFact
  | .no => .absent
  | .conflict => .conflict

def joint (a : Fault.File) (t : Moment) (xs : List Action) (l : Loss) :=
  if Many.distinct (xs.map Action.key) && !xs.any (fun x => results a.breach x==.conflict) &&
      xs.any (fun x => results a.breach x==.yes)
  then Fault.award .business .text a t l else none

theorem joint_iff (a t xs l b) : joint a t xs l=some b ↔
    Many.Distinct (xs.map Action.key) ∧ (∀ x ∈ xs, results a.breach x≠.conflict) ∧
    (∃ x ∈ xs, results a.breach x=.yes) ∧ Fault.award .business .text a t l=some b := by
  unfold joint
  rw [Defects.if_result]
  simp [Many.distinct_iff,List.any_eq_true,and_assoc]
  intro _ _ _ _ _
  rw [← Bool.not_eq_true]
  simp [List.any_eq_true]

theorem once (a t xs l b) (h : joint a t xs l=some b) :
    b.units=l.units ∧ b.debtor=a.breach.debt.debtor ∧ b.creditor=a.breach.debt.creditor := by
  obtain ⟨_,_,_,h⟩ := (joint_iff ..).mp h
  obtain ⟨_,_,_,rfl⟩ := (Fault.attach ..).mp h
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Redress.Actors
