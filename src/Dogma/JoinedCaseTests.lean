import Dogma.JoinedCase
import Dogma.JoinedCoverTests
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

namespace Dogma.Public.Casebook.Tests
open Joined Joined.Payments Backstop.Tests

def withPlea (b : Payments.File) : File := ⟨b,some (clear b)⟩
def source := withPlea small
def uncovered : Amounts := ⟨35,40,some 40,32,40,some 32,some 40⟩
def secured : Amounts := ⟨35,40,some 25,25,25,some 25,some 25⟩
def mix (x y : Amounts) := {x with protectedByClaim:=y.protectedByClaim, collectibleByClaim:=y.collectibleByClaim}

theorem distinct :
    compatible source uncovered=true ∧ compatible source secured=true ∧
    compatible source (mix uncovered secured)=false ∧
    compatible source (mix secured uncovered)=false := by
  repeat' first | apply And.intro | rfl

theorem cannotMerge :
    ¬ ∀ (f : File) (a b : Amounts), compatible f a=true →
      compatible f b=true → compatible f (mix a b)=true := by
  intro h
  have k := h source uncovered secured distinct.1 distinct.2.1
  rw [distinct.2.2.1] at k
  contradiction

theorem noComposite :
    ¬ ∃ z, Backstop.Supported source.events source.defences z ∧
      amounts z=mix uncovered secured := by
  rw [← possible,distinct.2.2.1]
  decide

def noSetoff : Amounts := ⟨0,75,some 60,60,60,some 60,some 60⟩
def withoutPlea (a : Amounts) := {a with collectibleByClaim:=none, collectibleInFull:=none}
def lost := {uncovered with collectibleByClaim:=some 0, collectibleInFull:=some 0}

theorem alternatives :
    compatible (withPlea Backstop.Tests.possible) noSetoff=true ∧
    compatible (withPlea Backstop.Tests.possible) secured=true ∧
    compatible (withPlea excluded) noSetoff=true ∧
    compatible (withPlea excluded) secured=false ∧
    compatible (withPlea noLetter) noSetoff=true ∧
    compatible (withPlea noLetter) secured=false := by
  repeat' first | apply And.intro | rfl

theorem unknownIsNotZero :
    compatible ⟨small,none⟩ (withoutPlea uncovered)=true ∧
    compatible ⟨small,none⟩ lost=false ∧
    compatible ⟨small,wrong small⟩ (withoutPlea uncovered)=true ∧
    compatible ⟨small,wrong small⟩ lost=false ∧
    compatible ⟨small,over small⟩ lost=true ∧
    compatible ⟨small,over small⟩ (withoutPlea uncovered)=false := by
  repeat' first | apply And.intro | rfl

def two := {small with more:=[Trial.extra 7 7 3 18,Trial.extra 10 7 3 19]}
def repeated := {small with more:=[Trial.extra 7 7 3 18,Trial.extra 10 7 3 18]}

def tied := {small with more:=[Trial.extra 8 7 3 18,Trial.extra 10 7 3 19]}

theorem payments :
    compatible (withPlea two) ⟨35,26,some 26,26,26,some 26,some 26⟩=true ∧
    compatible (withPlea two) ⟨35,26,some 25,25,25,some 25,some 25⟩=true ∧
    (read (withPlea repeated)).old.refusal=some .orderOrId ∧
    (read (withPlea repeated)).rows=[] ∧
    (read (withPlea tied)).old.refusal=some (.badRows [Trial.extra 8 7 3 18]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Public.Casebook.Tests
