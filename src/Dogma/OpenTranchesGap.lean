import Dogma.OpenTranchesTests
set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Tests
open Book.Account.Tests (line)

def finalSteps := [line 1 2 2 40,line 2 3 3 58]
theorem lastTwo :
    ask short [0] finalSteps=some 2 ∧
    ask short [2] finalSteps=some 0 ∧
    ask short [3] finalSteps=some 1 ∧
    ask short [0,3] finalSteps=some 2 ∧
    ask short [3] (finalSteps ++ [line 3 0 0 1])=some 1 ∧
    ask short [3] (finalSteps ++ [line 3 0 3 1])=some 0 ∧
    ask short [0] (finalSteps ++ [line 3 0 0 1])=some 1 ∧
    ask short [0] (finalSteps ++ [line 3 0 3 1])=some 1 ∧
    ask short [0] (finalSteps ++ [line 3 0 0 1,line 3 0 3 1])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.OpenTranches.Tests
