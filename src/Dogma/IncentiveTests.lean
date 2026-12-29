import Dogma.IncentiveLink
import Dogma.DamagesTests
set_option autoImplicit false
set_option maxHeartbeats 6050000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)

open Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)
def capital (x : Option Source) (gain cap : Nat) (ps : List (Item Delivery) := []) :=
  (examine .request .after t (day 6) (day 6) decided x (proveLoss 40) none pair ps gain cap).map
    fun r => (decide (r.regime=DamagesRule.cumulative),r.duePenalty,r.dueDamages,
      r.collectible,r.retained)
def plus := some (term .cumulative)
def both := some {term .cumulative with applies:=.unknown}

theorem scenarios :
    capital none 48 60=[(false,15,25,40,8)] ∧
    capital plus 48 60=[(true,15,40,55,0)] ∧
    capital both 48 60=[(false,15,25,40,8),(true,15,40,55,0)] ∧
    capital both 48 40=[(false,15,25,40,8),(true,15,40,40,8)] ∧
    capital both 48 60 [payIn 8 8 3 5]=[(false,10,25,35,13),(true,10,40,50,0)] ∧
    capital plus 48 60 [payIn 8 8 3 5]=[(true,10,40,50,0)] ∧
    capital (some {term .cumulative with affected:=8}) 48 60=[(false,15,25,40,8)] ∧
    capital (some {term .cumulative with applies:=.conflict}) 48 60=[] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Injury.Selection.Incentive
