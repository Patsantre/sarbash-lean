import Dogma.ExclusiveForecast
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
namespace Dogma.Injury.Selection.Forecast.Samples
open Trials (t filing term proveLoss)
open Forfeit.Court.Total.Trials (pair)
open Redress.Fault.Trials (day)
open Obligations.Damages.PenaltyRecovery (Remedy)
def claim (fee harm : Nat) (k : Remedy) :=
  let a := {pair with charge:={pair.charge with units:=fee},loss:={pair.loss with units:=harm}}
  petition .accrued .request t (day 6) [] (filing 9 .filed k) (some (term .exclusive))
    (proveLoss harm) a []
theorem bounds :
    fits 6 10 8 2=true ∧ fits 6 10 7 2=false ∧ fits 6 10 9 2=false ∧
    fits 10 6 8 2=false ∧ fits 6 10 3 2=false ∧ best 6 10=2 ∧ best 6 11=3 ∧
    claim 8 6 .penalty=[(.exclusive,8)] ∧ claim 8 10 .penalty=[(.exclusive,8)] ∧
    claim 8 10 .damages=[] ∧ claim 8 11 .penalty=[(.exclusive,8)] ∧
    claim 3 10 .penalty=[(.exclusive,3)] ∧ claim 3 10 .damages=[] := by decide
theorem onlyEight (fee) : Accurate 6 10 fee 2 ↔ fee=8 := by
  rw [← allOutcomes]
  simp only [fits,decide_eq_true_eq]
  omega
theorem wider : ¬ ∃ fee, Accurate 6 11 fee 2 := by rw [feasible];decide
end Dogma.Injury.Selection.Forecast.Samples
