import Dogma.PromiseReceipts
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Promise.Receipts.Check
open Window
def payment (n : Nat) (u := 1) (pos := 3) (who := 0) (payee := 1) : Item Delivery :=
  ⟨u,11,⟨3,pos⟩,⟨7,who,payee,.money 1,n⟩⟩
def total (xs : List (Item Delivery)) (spent := 0) (t := Moment.mk 3 4) :=
  (evaluate {both with spent:=spent} old 1 t xs).map fun z =>
    (z.account.openAmount,z.account.extra,z.request.map (·.qty))

theorem discharged :
    total []=some (70,0,some 70) ∧
    total [payment 69]=some (1,0,some 1) ∧
    total [payment 70]=some (0,0,none) ∧
    total [payment 71]=some (0,1,none) ∧
    total [payment 50,payment 20 2 4]=some (0,0,none) ∧
    total [payment 50,payment 20 1 4]=none ∧
    total [payment 70 2 4] 0 ⟨3,3⟩=none ∧
    total [payment 70 1 3 4]=none ∧
    total [payment 70 1 3 0 4]=none ∧
    total [payment 50] 87=some (20,0,some 13) ∧
    total [payment 50] 100=some (20,0,none) ∧
    total [] 0 ⟨3,1⟩=some (70,0,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Receipts.Check
