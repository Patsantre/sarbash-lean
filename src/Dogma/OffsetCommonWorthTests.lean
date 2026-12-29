import Dogma.OffsetCommonWorth
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
namespace Dogma.Offset.CommonObject.Worth.Tests
open Hearing.Examples

def grainPair (k : Nat) (g := true) :=
  (swapObjects (record 7 4 7) (.thing 5) (.thing k) true g).d

theorem posted :
    openClaims (grainPair 5) {}=some ⟨0,3,0,4⟩ ∧ openClaims (grainPair 7) {}=none ∧
    openClaims (grainPair 5 false) {}=none ∧
    closePair (swapObjects (record 7 4 7) (.thing 5) (.thing 5))=some ⟨0,3,0,4⟩ ∧
    closePair (swapObjects (record 7 4 7) (.thing 5) (.thing 7))=some ⟨4,7,0,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem saved :
    ∀ r : Price, Positive r →
      (7-3) * r (.thing 5) = (4-0) * r (.thing 5) := by
  exact (charged posted.1).2.2.2

theorem limit :
    (∀ a b : Object, Even a b 0 0) ∧
    (Even (.work 5) (.work 5) 4 4 ∧
      openClaims (swapObjects (record 7 4 7) (.work 5) (.work 5)).d {}=none) ∧
    (¬ Even (.thing 5) (.thing 7) 4 4) ∧
    4 * apart (.thing 7) (.thing 5) = 4 ∧ 4 * apart (.thing 7) (.thing 7) = 8 := by
  refine ⟨fun a b => (even_iff ..).mpr ⟨rfl,.inl rfl⟩,⟨fun _ _ => rfl,rfl⟩,?_,rfl,rfl⟩
  simp [even_iff]
end Dogma.Offset.CommonObject.Worth.Tests
