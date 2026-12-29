import Dogma.ActualRankTrials
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Series.Trials
open Refund.Test (transfer)
def after10 := back split90 [transfer 1 4 10]
theorem edge :
    row after10 4=some (0,210,6) ∧ row after10 3=some (0,180,6) ∧
    row after10 2=some (90,0,6) ∧
    feasible after10 .author .ordinary 15 65=true ∧
    feasible after10 .author .ordinary 16 65=false ∧
    feasible after10 .author .ordinary 14 66=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Account.PaymentRanks.Series.Trials
