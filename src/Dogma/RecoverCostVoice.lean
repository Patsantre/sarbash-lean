import Dogma.RecoverCostTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

namespace Dogma.Secondary.RecoverCost
open Tests Correspondence.Settlement.Writ
open Correspondence.Settlement.Writ.Requests.Tests (at11)




theorem findError {d m t u xs c full r s}
    (run : evaluate d m t u xs c full = some (r,s))
    (balance : (r.basis.cost.join s.basis.cost).Restored (repaid xs))
    (gap : ¬ (Closed r ∧ Closed s)) :
    0 < r.account.extra ∨ 0 < s.account.extra := by
  by_cases h : r.account.extra = 0
  · right
    exact Nat.pos_of_ne_zero (fun k => gap (((balances run).2.2.2 h k).mp balance))
  · exact Or.inl (Nat.pos_of_ne_zero h)

theorem secondPaidFirst :
    trial [y] = some (still left, settled last) ∧
    trial [y, {x with uid := 84, time := at11 4}] =
      some (settled left, settled last) ∧
    trial [y, {y with uid := 84, time := at11 4}] =
      some (still left, ⟨last,2,⟨1,0,1⟩⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.RecoverCost
