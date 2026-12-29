import Dogma.BankNegativeTests
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
namespace Dogma.Guarantee.BankNegative.Audit
open Trial (pair collect act)
def part := Ledger.money 44 18 2 8 38
def plus (n : Nat) := Ledger.money 45 18 3 8 n
def read (n : Nat) := pair 40 false [part,plus n]



theorem serial :
    collect (read 1) (act 40) ⟨18,2⟩=some 2 ∧
    collect (read 1) (act 40) ⟨18,3⟩=some 1 ∧
    collect (read 2) (act 40) ⟨18,2⟩=some 2 ∧
    collect (read 2) (act 40) ⟨18,3⟩=some 0 ∧
    collect (read 3) (act 40) ⟨18,3⟩=none ∧
    collect (pair 40 false [part,{plus 1 with uid:=44}])=none ∧
    collect (pair 40 false [plus 1,part])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.BankNegative.Audit
