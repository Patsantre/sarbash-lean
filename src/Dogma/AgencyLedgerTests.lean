import Dogma.AgencyOnce
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Agency.Ledger.Examples
open Recipient

def pass (p n : Nat) (w := 20) (k := 71) := Item.mk (90+p) 3 ⟨4,p⟩ (Delivery.mk k 99 w (.money 1) n)
def leg : Leg := ⟨{paid 99 with what:={(paid 99).what with units:=37}},[pass 3 12,pass 5 25]⟩
def direct : Leg := ⟨⟨74,3,⟨4,2⟩,⟨7,10,20,.money 1,9⟩⟩,[]⟩
def both := [leg,direct]
def crossed (xs : List Leg) (p : Nat) (c : Capacity := .none) :=
  let f := agency 99 c
  if accepted f xs then some (volume debt ⟨4,p⟩ (payments .author f xs)) else none

theorem sequence :
    crossed both 0=some 0 ∧ crossed both 1=some 0 ∧ crossed both 2=some 9 ∧
    crossed both 3=some 21 ∧ crossed both 5=some 46 ∧
    crossed [direct,leg] 4=some 21 ∧
    crossed both 1 .valid=some 37 ∧ crossed both 3 .valid=some 46 ∧
    crossed both 5 .valid=some 46 ∧
    crossed both 1 (.revoked false false true)=some 37 ∧
    crossed both 1 (.revoked false true true)=some 0 ∧
    crossed both 1 .forged=some 0 ∧
    crossed [{leg with later:=[pass 3 12 82,pass 5 25]}] 5=some 25 := by
  repeat' first | apply And.intro | rfl

theorem excluded :
    crossed [leg,leg] 5=none ∧
    crossed [leg,{direct with first:={direct.first with uid:=93}}] 5=none ∧
    crossed [leg,{direct with first:={direct.first with time:=⟨4,5⟩}}] 5=none ∧
    crossed [{leg with later:=[pass 3 13,pass 5 25]}] 5=none ∧
    crossed [{leg with later:=[pass 3 12,pass 5 25 20 72]}] 5=none ∧
    crossed [{leg with later:=[pass 5 25,pass 3 12]}] 5=none ∧
    crossed [{leg with later:=[pass 1 37]}] 5=none ∧
    crossed [{leg with later:=[pass 4 37 99]}] 5=none ∧
    crossed [{leg with later:=[{pass 2 37 with deal:=4}]}] 5=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Agency.Ledger.Examples
