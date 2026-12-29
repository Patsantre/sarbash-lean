import Dogma.PromiseDisagreement
import Dogma.PromiseSelectionTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000
namespace Dogma.Personal.Promise.Selection.Disagreement.Tests
open Selection.Tests (money sooner twice)
open Window (owed)
def c : Case := ⟨100,2,⟨1,1⟩,twice,[owed old,owed fresh],⟨4,0⟩⟩
def size70 := {money with size:=some 70}
def size80 := {money with size:=some 80}
def a : Suit := ⟨1,2,100,7,.money 1,70⟩
def b : Suit := ⟨1,2,100,8,.money 1,80⟩

theorem alternatives :
    possible c [size70,size80] a=true ∧ possible c [size70,size80] b=true ∧
    certain c [size70,size80] a=false ∧ certain c [size70,size80] b=false ∧
    certain c [size70] a=true ∧ possible c [size70] b=false ∧
    certain c [size80] b=true ∧ possible c [size80] a=false ∧
    certain c [size70,sooner] a=true ∧ certain c [] a=false ∧
    possible c [money] a=false ∧ possible c [money] b=false ∧
    possible c [size70,size80] {a with qty:=80}=false ∧
    ready c size70 .oralAgreement a=false ∧
    ready c size80 .oralAgreement b=false := by
  repeat' first | apply And.intro | rfl

theorem scope :
    certain {c with cut:=⟨3,2⟩} [size80] b=false ∧
    certain {c with cut:=⟨3,2⟩} [size70] a=true ∧
    certain {c with surety:=3} [size70] a=false ∧
    certain {c with debts:={twice with complete:=.unknown}} [size70] a=false ∧
    certain {c with books:=[owed fresh]} [size70] a=false ∧
    certain c [size70,money] a=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Selection.Disagreement.Tests
