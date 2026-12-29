import Dogma.ShareAfterCashTests
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4500000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash.Tests
open Refund.Test (transfer)


def edge (i : Person) := post [transfer 1 4 14,transfer 2 4 2 i]
theorem sameExpense :
    room (post [transfer 1 4 14]) 4 2=some 1 ∧
    room (post [transfer 1 4 14]) 4 3=some 30 ∧
    check (edge 2)=false ∧ check (edge 3)=true ∧
    room (edge 3) 4 2=some 1 ∧ room (edge 3) 4 3=some 28 ∧
    check (post [transfer 1 4 14,transfer 2 4 1 2,transfer 3 4 1 3])=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash.Tests
