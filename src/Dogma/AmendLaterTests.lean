import Dogma.AmendLater
import Dogma.AmendChainTests
set_option autoImplicit false
namespace Dogma.Personal.Amend.Chain.Later.Check
open Chain.Tests (ids f up next yes)
def changedAgain := {next with proposal:={next.proposal with terms:=⟨109,11⟩}}
def observe (m : View) (r a : Nat) (t:=8) (who:=2) :=
  let consent := {yes r with item:=⟨8,r,a⟩,link:={ids with surety:=who}}
  inspect m .whole {f with cut:=t,known:=t} [{up with consents:=[consent]},changedAgain]

def old : Option State := some (⟨109,11⟩,⟨105,12⟩)
def current : Option State := some (⟨109,11⟩,⟨109,11⟩)
theorem late :
    observe .final 7 7 6=old ∧ observe .beforeNext 7 7 6=old ∧
    observe .final 7 7=current ∧ observe .beforeNext 7 7=old ∧
    observe .final 7 4=current ∧ observe .beforeNext 7 4=old ∧
    observe .final 4 7=current ∧ observe .beforeNext 4 7=old ∧
    observe .final 5 5=current ∧ observe .beforeNext 5 5=current ∧
    observe .beforeNext 6 5=old ∧ observe .beforeNext 5 6=old ∧
    observe .beforeNext 7 7 8 3=none ∧ observe .final 7 7 8 3=none := by
  repeat' first | apply And.intro | rfl

theorem one (v f x) :
    inspect .beforeNext v f [x]=run v f [x] := by
  rw [agree,inspected]
  simp [Before]
end Dogma.Personal.Amend.Chain.Later.Check
