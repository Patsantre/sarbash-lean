import Dogma.GroundOutstandingTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
namespace Dogma.Overdue.GroundOutstanding.Split
open Tests (wire avoid kept amount base)
def steps := [wire 40,wire 20 32 ⟨5,3⟩ 18]
def send (n q : Nat) := avoid n .yes steps ⟨5,q⟩
theorem stamp :
    paid (send 60 2) ⟨5,2⟩=40 ∧ paid (send 60 2) ⟨5,4⟩=60 ∧
    base (send 60 2)=some 40 ∧ base (send 40 2)=none ∧
    base (send 60 3)=none ∧ base (send 40 3)=some 40 ∧
    base (kept 60 .no steps ⟨5,3⟩)=some 40 ∧
    amount (send 60 2)=amount (send 40 3) ∧
    amount (send 60 2)=some 3 := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.GroundOutstanding.Split
