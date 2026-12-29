import Dogma.EconomicRecovery
import Dogma.InjuryRestore
set_option autoImplicit false
namespace Dogma.Injury.Restitution
open Obligations.Damages (Trading)



structure Sheet where
  key : Key
  transaction : Item Delivery
  deriving DecidableEq, Repr

def trace (f : File) (es : List Sheet) :=
  Many.distinct (es.map Sheet.key) &&
    es.all (fun e => decide (e.transaction ∈ f.entries)) &&
    f.entries.all (fun a => es.any (fun e => e.transaction==a))

def certified (v : Reading) (f : File) (es : List Sheet) :=
  if trace f es then review v f else none

theorem onSheets (v f es a) : certified v f es=some a ↔
    Many.Distinct (es.map Sheet.key) ∧ (∀ e ∈ es, e.transaction ∈ f.entries) ∧
    (∀ x ∈ f.entries, ∃ e ∈ es, e.transaction=x) ∧ review v f=some a := by
  rw [certified,Defects.if_result]
  simp [trace,Many.distinct_iff,List.all_eq_true,List.any_eq_true,and_assoc]

theorem sameTransfers (v f es gs) (h : trace f es=true) (k : trace f gs=true) :
    certified v f es=certified v f gs := by simp [certified,h,k]



structure Scenario where
  revenue : Nat
  expenses : Nat
  deriving DecidableEq, Repr

structure Record where
  base : File
  asset : Value.Repair.Asset
  actions : List Value.Repair.Action
  realRevenue : Nat
  opportunity : Evidence
  deriving Repr

def effect (x : Record) (s : Scenario) : Trading :=
  ⟨s.revenue,s.expenses,x.realRevenue,(Value.Repair.entries x.actions).overhead⟩

def sameMatter (x : Record) :=
  let a := x.asset
  let h := x.base.impact.loss
  a.loss==h.id && a.happened==h.atTime && a.owner==h.victim &&
  a.liable==h.responsibleFor && a.coin==h.currency && x.opportunity==.yes &&
  (x.actions.all (fun e => x.base.entries.all fun b => e.event != b.uid))

def gross (x : Record) (s : Scenario) (paid : Nat) :=
  Value.Repair.decideBill .combined x.asset (.contract x.base.impact.file.breach.debt)
    x.base.known x.actions (effect x s) paid

def fixed (x : Record) (n : Nat) : File :=
  let h := x.base.impact
  {x.base with impact:={h with loss:={h.loss with units:=n}}}

def evaluate (v : Reading) (x : Record) (s : Scenario) : Option Account := do
  if sameMatter x then
    let n ← gross x s 0
    review v (fixed x n)
  else none

theorem evaluate_iff (v x s a) : evaluate v x s=some a ↔
    sameMatter x=true ∧ ∃ n b, gross x s 0=some n ∧
      Accounted v (fixed x n) b ∧ Balances n (volumeOf (fixed x n) b) a := by
  simp only [evaluate,Defects.if_result,bind,Option.bind_eq_some,review_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,g,b,h,t⟩
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (remedy ..).mp h.1
    exact ⟨_,_,g,h,t⟩
  rintro ⟨n,b,g,h,t⟩
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (remedy ..).mp h.1
  exact ⟨_,g,_,h,t⟩

theorem lessPaid (x s p n) (h : gross x s 0=some n) :
    gross x s p=some (n-p) := by
  obtain ⟨d,c,k,t⟩ := (Value.Repair.overview ..).mp h
  apply (Value.Repair.overview ..).mpr
  exact ⟨d,c,k,by simp only [Value.Position.bill] at t ⊢;omega⟩

theorem restores (v x s a) (h : evaluate v x s=some a) :
    ∃ n b, Accounted v (fixed x n) b ∧
      let t := Value.Repair.Balanced x.asset x.actions (effect x s) (volumeOf (fixed x n) b)
      t a.openAmount ∧ ∀ m, t m → a.openAmount≤m := by
  obtain ⟨_,n,b,k,g,r⟩ := (evaluate_iff ..).mp h
  have z := lessPaid x s (volumeOf (fixed x n) b) n k
  have eq : n-volumeOf (fixed x n) b=a.openAmount :=
    congrArg Account.openAmount ((settle_iff ..).mpr r)
  rw [eq] at z
  exact ⟨_,_,g,((Value.Repair.restores ..).mp z).2.2⟩

def estimate (v : Reading) (x : Record) (plans : List Scenario) (n : Nat) : Evidence :=
  if plans.isEmpty then .conflict
  else if x.opportunity==.conflict then .conflict
  else if plans.all (fun s => (evaluate v x s).isSome) then
    Evidence.conclude plans (fun s => (evaluate v x s).any fun r => decide (0<n ∧ n≤r.openAmount))
  else .unknown

theorem opportunity (v x plans n) (k : estimate v x plans n=.yes) :
    plans≠[] ∧ x.opportunity=.yes := by
  have t (s a) (h : evaluate v x s=some a) : x.opportunity=.yes := by
    have g := ((evaluate_iff ..).mp h).1
    simp [sameMatter] at g
    exact g.1.2
  cases plans with
  | nil => simp [estimate,List.isEmpty] at k
  | cons s ss =>
    have u : (evaluate v x s).isSome=true := by
      by_cases e : x.opportunity=.conflict
      · simp [estimate,e,List.isEmpty] at k
      cases a : evaluate v x s <;> simp [estimate,List.isEmpty,e,a] at *
    cases a : evaluate v x s with
    | none => simp [a] at u
    | some z => exact ⟨by simp,t s z a⟩
end Dogma.Injury.Restitution
