import Dogma.NoCoercionTests
set_option autoImplicit false
namespace Dogma.Conditions.NoCoercion.Tests
open Music VoluntaryBonus
def withBoth (a b : Rider) : Docket :=
  ⟨[a,b],some [.extra b,.term fine,.principal premium,.extra a,.term loss]⟩

def paidOut (n : Nat) : Rider := ⟨93,premium,some true,.expense 0 n⟩



theorem cannotNet :
    free offer (withBoth (charge 5 4) (paidOut 0)) = some true ∧
    free offer (withBoth (charge 5 4) (paidOut 1)) = some false ∧
    free offer (withBoth (charge 5 6) (paidOut 0)) = some false ∧
    free offer (withBoth (charge 5 4) {paidOut 1 with source:=91}) = none ∧
    effects offer (withBoth (charge 5 4) (paidOut 1)) true = some [.extra (paidOut 1)] ∧
    alternative completePay (remit 30) back (withBoth (charge 5 4) (paidOut 0)) = some true ∧
    alternative completePay (remit 30) back (withBoth (charge 5 4) (paidOut 1)) = some false := by
  repeat' first | apply And.intro | rfl
end Dogma.Conditions.NoCoercion.Tests
