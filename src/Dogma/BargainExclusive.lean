import Dogma.ExclusiveForecastTests




set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 21000
namespace Dogma.Injury.Selection.Forecast.Bargain
open Trials (t filing term proveLoss)
open Forfeit.Court.Total.Trials (pair payIn)
open Redress.Fault.Trials (day)
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)

def bonds (p d : Nat) := {pair with
  charge:={pair.charge with units:=p},loss:={pair.loss with units:=d}}
def letter (m : Remedy) := filing 9 .filed m
def request (p d : Nat) (m : Remedy) (ps : List (Item Delivery)) :=
  petition .accrued .request t (day 6) [] (letter m) (some (term .exclusive))
    (proveLoss d) (bonds p d) ps

theorem connected (p d) : joins t (proveLoss d) (bonds p d)=true := by
  have a : (bonds p d).loss.units == Redress.Cap.full (proveLoss d) := by rw [beq_iff_eq]; rfl
  simp only [joins,a]
  rfl

theorem amount (p d m ps) :
    request p d m ps =
      if Trace.ordered ps=true ∧ EventKeys.disjoint [letter m] ps=true ∧
          m=.penalty ∧ (read t (bonds p d) (letter m).time ps).2=0
      then [(.exclusive,p-(read t (bonds p d) (letter m).time ps).1)] else [] := by
  have ok : filed t (day 6) (letter m)=true := by cases m <;> rfl
  have one : allowed .request t (letter m).time (day 6) [letter m]
      (some (term .exclusive))=[.exclusive] := by cases m <;> rfl
  cases s : Trace.ordered ps <;> cases u : EventKeys.disjoint [letter m] ps <;>
    simp [request,petition,legalChoice,ok,settle,connected,s,u,one]
  have kind : (letter m).what.remedy=m := rfl
  have units : (bonds p d).charge.units=p := rfl
  cases m <;> simp [kind,units,permits,incompatibleCash,sought,remaining,left,base,
    DamagesRule.split,DamagesRule.remaining,List.filter_cons]

theorem only (p d ps) : request p d .damages ps=[] := by simp [amount]

theorem priced (p d : Nat) :
    Samples.claim p d .penalty=[(.exclusive,p)] ∧ Samples.claim p d .damages=[] := by
  change request p d .penalty []=_ ∧ request p d .damages []=_
  rw [amount,only]
  simp only [show Trace.ordered ([] : List (Item Delivery)) = true by rfl,
    show EventKeys.disjoint [letter .penalty] ([] : List (Item Delivery))=true by rfl,
    show read t (bonds p d) (letter .penalty).time []=(0,0) by rfl]
  simp

theorem actual :
    request 7 10 .penalty [payIn 8 8 3 3]=[(.exclusive,4)] ∧
    request 7 10 .damages [payIn 8 8 3 3]=[] ∧
    request 7 10 .penalty [payIn 8 8 3 7]=[(.exclusive,0)] ∧
    request 7 10 .damages [payIn 8 8 3 7]=[] ∧
    request 7 10 .penalty [payIn 8 9 3 3]=[] ∧
    request 7 10 .penalty [payIn 8 8 4 3]=[(.exclusive,7)] ∧
    request 7 11 .penalty []=[(.exclusive,7)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Selection.Forecast.Bargain
