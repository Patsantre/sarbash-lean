import Dogma.PaymentRanksTests



set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 16000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Tests
open Refund.Test (transfer)
def rem := payback rest [transfer 1 4 9]

theorem lastUnit :
    fits rem .author .ordinary 15 66=true ∧
    fits rem .author .ordinary 16 66=false ∧
    fits rem .author .ordinary 14 67=false ∧
    fits rem .author .ordinary 81 0=true ∧
    fits rem .author .ordinary 82 0=false ∧
    row rem 3=some (0,180,6) ∧ row rem 4=some (0,216,6) ∧
    fits rest .author .ordinary 14 67=true := by
  repeat' first | apply And.intro | rfl

theorem oneExpense :
    ∀ (n q : Nat), fits rem .author .ordinary n q=true → n+q≤81 := by
  intro n q h
  obtain ⟨r,z,m,u,a,_,_,_,_,b⟩ := (fits_iff ..).mp h
  have p := (external_iff ..).mpr a
  have equal : external rem=some (.all,⟨0,90,0⟩) := by rfl
  rw [equal] at p
  have s := (Prod.mk.inj (Option.some.inj p)).2
  subst z
  change n+q+9≤90 at b
  omega

end Dogma.Personal.Team.Book.Account.PaymentRanks.Tests
