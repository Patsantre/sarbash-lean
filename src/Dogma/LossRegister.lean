import Dogma.LossValueTrials



set_option autoImplicit false
namespace Dogma.Injury.Value.Register
open Obligations.Damages (Trading)

structure Outlay where
  event : Key
  document : Key
  spent : Moment
  known : Moment
  money : Nat
  deriving DecidableEq, Repr

structure File where
  machine : Key
  late : Moment
  returned : Moment
  income : Income
  direct : Line
  directEvent : Key
  profitId : Key
  trade : Trading
  costs : List Outlay
  opportunity : Bool
  returnedValue : Nat
  restoredId : Key
  paid : Nat

def sumCosts : List Outlay → Nat
  | [] => 0
  | e::es => e.money + sumCosts es

def check (f : File) (s : Moment) :=
  f.late.earlier f.returned && f.returned.through s &&
  f.income.earned.through f.income.known && f.income.known.through s &&
  Many.distinct (f.costs.map Outlay.event) && Many.distinct (f.costs.map Outlay.document) &&
  f.costs.all (fun e => e.event != f.directEvent && e.money > 0 &&
    e.spent.through e.known && e.known.through s) &&
  sumCosts f.costs == f.trade.actualCosts

def Evidence (f : File) (s : Moment) :=
  f.late.earlier f.returned=true ∧ f.returned.through s=true ∧
  f.income.earned.through f.income.known=true ∧ f.income.known.through s=true ∧
  Many.Distinct (f.costs.map Outlay.event) ∧ Many.Distinct (f.costs.map Outlay.document) ∧
  (∀ e ∈ f.costs, e.event ≠ f.directEvent ∧ e.money > 0 ∧
    e.spent.through e.known=true ∧ e.known.through s=true) ∧
  sumCosts f.costs = f.trade.actualCosts

theorem evidence (f s) : check f s=true ↔ Evidence f s := by
  simp [check,Evidence,Many.distinct_iff,List.all_eq_true,and_assoc]

def assess (v : ProfitRule) (f : File) (s : Moment) : Option Award := do
  if check f s then
    let n ← gain f.machine f.late f.returned s f.income
    decideLoss f.direct f.profitId s v f.trade f.opportunity n f.returnedValue f.paid f.restoredId
  else none

theorem conclusions (v f s a) : assess v f s=some a ↔
    Evidence f s ∧ ∃ n, gain f.machine f.late f.returned s f.income=some n ∧
      f.direct.loss ≠ f.profitId ∧ f.direct.loss=f.restoredId ∧ f.direct.known.through s=true ∧
      calculate (charge f.direct) (profit v f.trade f.opportunity n) f.returnedValue f.paid=a := by
  cases k : check f s <;> cases g : gain f.machine f.late f.returned s f.income <;>
    simp [assess,←evidence,k,g,result]

theorem noDuplication (v f s) (e : Outlay) (k : e ∈ f.costs) (u : e.event=f.directEvent) :
    assess v f s=none := by
  cases g : assess v f s with
  | none => rfl
  | some a => exact False.elim (((conclusions ..).mp g).1.2.2.2.2.2.2.1 e k |>.1 <| u)

theorem noForecast (v f s) (late : f.income.known.through s=false) :
    assess v f s=none := by simp [assess,check,late]

theorem incomeUsed (v f s a) (d : assess v f s=some a)
    (more : a.expected ≠ profit v f.trade f.opportunity 0) :
    f.late.through f.income.earned=true ∧ f.income.earned.earlier f.returned=true ∧
    f.income.machine=f.machine ∧ f.income.fromDelay=true ∧
    f.income.known.through s=true ∧ f.income.earned.through f.income.known=true ∧
    a.expected=profit v f.trade f.opportunity f.income.amount := by
  obtain ⟨_,n,g,_,_,_,rfl⟩ := (conclusions ..).mp d
  have h : n>0 := Nat.pos_of_ne_zero (fun z => by subst n; exact more rfl)
  obtain ⟨p,q,r,i,j,k,e⟩ := (counted_gain _ _ _ _ _ _ h).mp g
  exact ⟨p,q,r,i,j,k,by rw [e];rfl⟩

namespace Trials
open Redress.Fault.Trials (day)
open Dogma.Injury.Value.Trials (l t rent cash)
def mill : File := ⟨81,day 8,day 10,rent 9,l,17,8,t,[],false,0,7,0⟩
def seen (f : File) (d : Nat) (v := ProfitRule.floor) := (assess v f (day d)).map Award.owing
def bill : Outlay := ⟨17,51,day 7,day 8,1⟩
def both : File :=
  {mill with income:=rent 7, opportunity:=true, direct:=cash 1, trade:=⟨100,100,0,1⟩,costs:=[bill]}

theorem dates :
    seen mill 11=none ∧ seen mill 12=some 64 ∧ seen mill 12 .substitute=some 64 ∧
    seen mill 12 .feasible=some 60 ∧
    seen {mill with opportunity:=true} 12 .feasible=some 90 ∧
    seen {mill with opportunity:=true} 12 .substitute=some 64 ∧
    seen {mill with income:=rent 10} 12=some 60 ∧
    seen {mill with machine:=80} 12=some 60 ∧
    seen {mill with returnedValue:=20,paid:=15} 12=some 29 := by decide

theorem receipts :
    seen both 12=none ∧ seen {both with costs:=[{bill with document:=52}]} 12=none ∧
    seen {both with directEvent:=18} 12=some 2 ∧
    seen {both with direct:=cash 0,directEvent:=18} 12=some 1 ∧
    seen {both with costs:=[],trade:=⟨100,100,0,0⟩} 12=some 1 ∧
    seen {both with costs:=[],directEvent:=18} 12=none ∧
    seen {both with directEvent:=18,costs:=[{bill with known:=day 13}]} 12=none ∧
    seen {both with directEvent:=18,trade:=⟨100,100,0,2⟩,costs:=[bill,{bill with document:=52}]} 12=none ∧
    seen {both with directEvent:=18,trade:=⟨100,100,0,2⟩,costs:=[bill,{bill with event:=19}]} 12=none ∧
    seen {both with directEvent:=18,trade:=⟨100,100,0,2⟩,costs:=[bill,⟨19,52,day 7,day 8,1⟩]} 12=some 3 := by decide
end Trials
end Dogma.Injury.Value.Register
