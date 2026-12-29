import Dogma.GainReturn
set_option autoImplicit false
namespace Dogma.One.GainReturn.Tests

def contribute (k n : Nat) (p : Nat := 10) (atPos : Nat := 2) : Item Delivery :=
  ⟨k,7,⟨5,atPos⟩,⟨4,20,p,.money 1,n⟩⟩

def offer (n : Nat) (l : Option Nat := some 0) : File :=
  { x := ⟨4,7,⟨5,1⟩,⟨10,20,1,100,true,l⟩⟩
    accepted := []
    offer := contribute 6 n 10 3 }

def paid (n : Nat) : File := {offer n with accepted:=[contribute 5 60]}

theorem origin :
    answer (offer 40 none) = .missingBasis ∧
    answer (offer 40 (some 100)) = .noExcess ∧
    answer (offer 40 (some 60)) =
      .examined {openClaim with units:=40} ⟨0,40,0⟩ false ∧
    answer (offer 40) = .examined openClaim ⟨0,100,0⟩ true := by decide

theorem rest :
    answer (paid 40) = .examined openClaim ⟨60,40,0⟩ false ∧
    answer (paid 39) = .examined openClaim ⟨60,40,0⟩ true ∧
    answer {paid 39 with exceptions:={usage:=true}} =
      .examined openClaim ⟨60,40,0⟩ false ∧
    answer {paid 39 with search:={Priority.gap with clashWithNature:=true}} =
      .otherRule openClaim ∧
    answer {paid 39 with search:={Priority.gap with specific:=.resolved ⟨8,1⟩}} =
      .otherRule openClaim := by decide

theorem invalid :
    answer {paid 40 with accepted:=[contribute 5 60 11]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 5 60 10 1]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 5 60 10 3]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 5 60 10 4]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 5 60,contribute 5 60]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 6 60]} = .badPayment ∧
    answer {paid 40 with accepted:=[contribute 4 60]} = .badPayment ∧
    answer {paid 40 with offer:=contribute 6 40 11 3} = .badPayment := by decide
end Dogma.One.GainReturn.Tests
