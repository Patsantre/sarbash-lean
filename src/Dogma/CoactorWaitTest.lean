import Dogma.CoactorNoticeTests
namespace Dogma.Personal.Team.Book.Account.Priority
open Notice Notice.Tests
open Tests (ask file)
open Allocation (single)
set_option maxRecDepth 15000
set_option maxHeartbeats 6300000
theorem waitForFourth : quote (file q [ask 2 1,ask 4 5]) (at4 4) single=some 0 ∧
    quote (file q [ask 2 1,ask 4 5]) (at4 6) single=some 70 ∧
    observed (file q [ask 2 1,ask 3 4,ask 4 5]) (ask 3 4) = some false ∧
    observed (file q [ask 2 1,ask 4 5,ask 3 6]) (ask 3 6) = some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Account.Priority
