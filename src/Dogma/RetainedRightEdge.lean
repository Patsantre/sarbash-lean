import Dogma.RetainedRightTests
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Backing.Return.RetainedRight.Tests
open Dogma.Backing.Return.Tests (transfer)
open Obligations.Security

def atMargin (n : Nat) := add both (refund n)
def oneMore := add (atMargin 10) (transfer 7 10 20 1 6 2 right)
def folded := add (atMargin 10) (transfer 7 10 20 1 6 2 (.right 46))
def repeated := add (atMargin 10) {(transfer 8 20 10 1 6 2 money) with uid:=(refund 10).uid}

theorem band :
    inspect (atMargin 9)=[(right,30,9,⟨0,21⟩,rest 20,⟨0,35⟩,rest 35)] ∧
    inspect (atMargin 10)=[(right,30,10,⟨0,20⟩,rest 20,⟨0,35⟩,rest 35)] ∧
    inspect {oneMore with cut:=⟨6,1⟩}=inspect (atMargin 10) ∧
    inspect oneMore=[(right,30,11,⟨0,19⟩,rest 19,⟨0,35⟩,rest 35)] ∧
    inspect oneMore=inspect (atMargin 11) ∧
    inspect folded=inspect (atMargin 10) ∧
    inspect repeated=[] := by
  repeat' first | apply And.intro | rfl



theorem noInferredConsent :
    (evaluate .relative oneMore).isEmpty=false ∧
    shares held (refund 10) {}=none ∧
    (shares held (refund 10) divisible).isSome=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Return.RetainedRight.Tests
