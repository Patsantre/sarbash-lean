import Dogma.IncentiveDocket
set_option autoImplicit false
set_option maxHeartbeats 4850000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)
open Redress


namespace Check
open Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)

def choices (es : List (Item Action)) (ps : List (Item Delivery) := [])
    (u := 6) (s := 6) (a := pair) (force := Evidence.unknown) :=
  (consider force .request .after t (day u) (day s) es Incentive.both
      (proveLoss 40) none a ps 48 60).map fun r => match r with
  | .noDuty => none
  | .values y => some (y.collectible,y.retained)

def fresh := payIn 8 8 3 5
def remitted := [none,some (35,13),some (50,0)]

theorem oneTrace :
    choices [firstDemand,firstDemand]=[] ∧
    choices [other,firstDemand]=[] ∧
    choices [firstDemand] [fresh,fresh]=[] ∧
    choices [firstDemand] [{fresh with uid:=firstDemand.uid}]=[] ∧
    choices [firstDemand] [] 6 5=[] ∧ choices [] [] 3 6=[] ∧
    choices [firstDemand] [] 6 6 {pair with feeEvent:=17}=[] ∧
    choices [firstDemand] [] 6 6 pair .no=[none] ∧
    choices [firstDemand,firstDemand] [] 6 6 pair .no=[] ∧
    choices [firstDemand]=none::readings ∧
    choices [firstDemand,other]=none::readings ∧ choices [firstDemand] [fresh]=remitted := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Injury.Selection.Incentive
