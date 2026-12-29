import Dogma.EndProtected
import Dogma.EndByCauseTests
set_option autoImplicit false
namespace Dogma.Personal.End.Other.Original.Probe
open Other.Tests (b q t suit pardon replacement)
def another := {b with deal:=91,debtor:=5}
def free := {pardon with deal:=91,toDebtor:=5}
def cover : Impediment.Cover := ⟨b,q⟩
def why (x : Dogma.Bond) (d : Document) := read cover x t d {} [suit]

theorem identity :
    remaining another q t (.pardon free []) {} [suit]=some 0 ∧
    why another (.pardon free [])=none ∧ why b (.pardon free [])=none ∧
    why {b with source:=b.source+1} (.pardon pardon [])=none ∧
    why b (.pardon pardon [])=some 0 ∧ why b (.instead replacement)=some 0 ∧
    why b (.setoff Stop.Circuit.Tests.applyNow)=some 0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.End.Other.Original.Probe
