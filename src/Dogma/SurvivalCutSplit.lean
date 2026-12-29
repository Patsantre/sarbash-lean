import Dogma.SurvivalCutTests
set_option autoImplicit false

namespace Dogma.Accepted.SurvivalCut.Tests

def laterWire (n claimNo : Nat) :=
  ({amount n with uid:=92,time:=atDay 5 1},
    {m with mark:=fun id => if id == 92 then ⟨claimNo,1⟩ else ⟨31,1⟩})

def two (n claimNo : Nat) :=
  let s := laterWire n claimNo
  run [amount 4,s.1] s.2

theorem splitClaim :
    two 2 31 = due 6 1 ∧ two 3 31 = due 7 0 ∧ two 4 31 = due 7 0 1 ∧
    two 3 32 = due 4 3 ∧ two 4 32 = due 4 3 ∧
    run [amount 4,{(laterWire 3 31).1 with uid:=90}] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Accepted.SurvivalCut.Tests
