import Dogma.TransactionEvent
import Dogma.FaithRent
set_option autoImplicit false
namespace Dogma.Origin.TransactionEvent
open Specific

def earlierLink : Record → Option Bond
  | .meetingOf _ _ old _ => old
  | .declaration _ w _ _ => w.original

theorem change (a old x z) (h : Permitted a old x (.altered z)) :
    ∃ b, old = some b ∧ 0 < b.units ∧ 0 < z.units ∧ z.units ≠ b.units := by
  cases old <;> cases x <;> simp [Permitted] at h
  · obtain ⟨_,_,_,pos,n,ne,rfl⟩ := h
    exact ⟨_,rfl,pos,n,ne⟩
  · obtain ⟨_,pos,_,_,lt,rfl⟩ := h
    refine ⟨_,rfl,?_,?_,?_⟩ <;> try dsimp
    all_goals omega

theorem different_amount (r c z) (h : examine r=some (c,.altered z)) :
    ∃ b, earlierLink r = some b ∧ 0 < b.units ∧ 0 < z.units ∧ z.units ≠ b.units := by
  rw [effects] at h
  cases r with
  | meetingOf m ps old x => exact change _ _ _ _ h.2.2
  | declaration ps w counter ready => exact change _ _ _ _ h.2

def attempt (debt : Bond) (n : Nat) :=
  let w := Scope.mk 10 (some debt) (.replacePrice n)
  examine (.declaration [⟨.statute,w⟩] w none false)

theorem no_new_value :
    signedVersion both (some b) (.replacePrice 4) = none ∧
    attempt b 4 = none ∧
    signedVersion both (some {b with units:=0}) (.replacePrice 7) = none ∧
    attempt {b with units:=0} 7 = none ∧
    signedVersion both (some {b with units:=0}) .release = none ∧
    attempt {b with conduct:=.abstain} 7 = none ∧
    attempt b 7 = some (⟨true,.unilateral,.none⟩,.altered {b with units:=7}) ∧
    signedVersion both (some b) (.replacePrice 3) =
      some (⟨true,.agreement,.none⟩,.altered {b with units:=3}) ∧
    Unilateral.permittedPrice Unilateral.rentDebt 100 = none := by decide

end Dogma.Origin.TransactionEvent
