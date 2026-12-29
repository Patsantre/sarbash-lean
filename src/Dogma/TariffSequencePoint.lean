import Dogma.TariffSequenceTests
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 17000
namespace Dogma.Cession.TariffSequence.Tests
open Mail.Trials (endDay)



def unconfirmed (n : Nat) (cs : List Confirmation) :=
  (evaluate (schedule 1 1 1 [] [fromSecond n]) .paragraph endDay cs).map
    fun a => (a.cash.net,a.extraOrders,a.unchecked,a.cash.burden)
def clear (cs : List Confirmation) :=
  (evaluate (schedule 1 1 1 [] []) .paragraph endDay cs).map
    fun a => (a.cash.net,a.extraOrders,a.unchecked,a.cash.burden)
theorem distinguish :
    clear [] = some (103,2,2,0) ∧
    clear [secondOK,secondOK] = some (103,2,1,0) ∧
    clear [secondOK,firstOK] = some (103,2,0,0) ∧
    clear [firstOK,secondOK,firstOK] = some (103,2,0,0) ∧
    unconfirmed 1 [secondOK,secondOK] = some (102,2,1,0) ∧
    unconfirmed 1 [firstOK,secondOK] = some (102,2,0,0) := by
  repeat' first | apply And.intro | rfl

theorem noRiskFromCash :
    ¬ ∃ predict : Int → Nat → Nat → Nat, ∀ cs a b i j,
      clear cs=some (a,b,i,j) → predict a b j=i := by
  rintro ⟨predict,h⟩
  have a := h [] 103 2 2 0 distinguish.1
  have b := h [secondOK,firstOK] 103 2 0 0 distinguish.2.2.1
  omega
end Dogma.Cession.TariffSequence.Tests
