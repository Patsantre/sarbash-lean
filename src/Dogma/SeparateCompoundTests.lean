import Dogma.SeparateCompound
import Dogma.InterestBondTrials
set_option autoImplicit false
namespace Dogma.Interest.Bonds.Layer

def signed : Clause := ⟨period.file.c.bond,22,true,true,⟨2,3⟩,⟨3,0⟩,⟨1,10⟩⟩
def trial (t : Clause) (p : Period := period) (n : Nat := 4) :=
  afterPayment p line (next n) t

theorem allocation :
    trial signed = some (two period 100 10,⟨0,6,100,0⟩,⟨6,10⟩) ∧
    trial signed change = some (two change 100 10,⟨0,10,96,0⟩,⟨10,10⟩) ∧
    trial signed period 10 = some (two period 100 10,⟨0,0,100,0⟩,⟨0,10⟩) ∧
    trial signed period 12 = some (two period 100 10,⟨0,0,98,0⟩,⟨0,10⟩) ∧
    trial signed part = some (two part 60 6,⟨0,2,60,0⟩,⟨2,10⟩) := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    trial {signed with agreed:=false} = none ∧
    trial {signed with connected:=false} = none ∧
    trial {signed with original:={signed.original with key:=21}} = none ∧
    trial {signed with original:={signed.original with creditor:=3}} = none ∧
    trial {signed with bill:=17} = none ∧
    trial {signed with start:=⟨2,2⟩} = none ∧
    trial {signed with stop:=⟨2,3⟩} = none ∧
    trial {signed with factor:=⟨1,0⟩} = none ∧
    afterPayment period line (asFee 4) signed = none ∧
    afterPayment part line {next 4 with uid:=88} signed = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Bonds.Layer
