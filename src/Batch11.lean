

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
namespace BoundaryC

def Fits (support bar answer : Bool) : Prop :=
  (support = true → answer = true) ∧ (bar = true → answer = false)
def Single (p n : Bool) : Prop :=
  ∃ r : Bool, Fits p n r ∧ ∀ s, Fits p n s → r = s
def OnlyIfSupported (p : Bool) : Prop :=
  (p = true → ∀ r, Fits p false r → r = true) ∧
  (p = false → Fits p false true ∧ Fits p false false)
theorem openBranch (p : Bool) : OnlyIfSupported p := by
  unfold OnlyIfSupported Fits
  cases p <;> decide
def Test (p n q m : Bool) : Prop :=
  OnlyIfSupported p ∧ OnlyIfSupported q ∧
  Single p n ∧ Single q m ∧
  ((∀ r, Fits p n r → Fits q m r) ↔ p = q) ∧
  ((∃ r, Fits p n r ∧ Fits q m r) ↔ p = q) ∧
  (p ≠ q → ∃ r s, Fits p n r ∧ Fits q m s ∧ r ≠ s)
theorem determines {p n : Bool} (h : p ≠ n) :
    Fits p n p ∧ ∀ s, Fits p n s → p = s := by
  cases p <;> cases n
  · exact (h rfl).elim
  · exact ⟨⟨fun f => f,fun _ => rfl⟩,fun _ k => (k.2 rfl).symm⟩
  · exact ⟨⟨fun _ => rfl,fun f => f.symm⟩,fun _ k => (k.1 rfl).symm⟩
  · exact (h rfl).elim
theorem separate {p n q m : Bool} (a : p ≠ n) (b : q ≠ m) : Test p n q m := by
  have u := determines a
  have v := determines b
  refine ⟨openBranch p, openBranch q, ⟨p,u⟩, ⟨q,v⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, fun h => ⟨p,q,u.1,v.1,h⟩⟩
  · exact fun h => (v.2 p (h p u.1)).symm
  · intro h r hr
    rw [←u.2 r hr,h]
    exact v.1
  · rintro ⟨r,h,k⟩
    exact (u.2 r h).trans (v.2 r k).symm
  · intro h
    subst q
    exact ⟨p,u.1,v.1⟩
def AtPoint (p n q m u v : Bool) : Prop :=
  Fits p n u ∧ Fits q m v
instance (p n q m u v : Bool) : Decidable (AtPoint p n q m u v) := by
  unfold AtPoint Fits
  infer_instance


namespace M2723







def positive (a b c d : Bool) := ((a && b) && (c || d))
def negative (a b c d : Bool) := (((!a) || (!b)) || ((!c) && (!d)))
def rival (a b c d : Bool) := ((a && b) && c)
def excluded (a b c d : Bool) := (((!a) || (!b)) || (!c))

theorem check :
    (∀ a b c d : Bool, Test (positive a b c d) (negative a b c d) (rival a b c d) (excluded a b c d)) ∧
    (∃ a b c d : Bool, positive a b c d ≠ rival a b c d) ∧
    AtPoint (positive true true false true) (negative true true false true) (rival true true false true) (excluded true true false true) true false ∧
    AtPoint (positive true true false false) (negative true true false false) (rival true true false false) (excluded true true false false) false false ∧
    (∀ a b c d : Bool, a = true → b = true → c = false → d = true → (positive a b c d = true ∧ rival a b c d = false)) ∧
    (∃ a b c d : Bool, b = true ∧ c = false ∧ d = true ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive false true false true = false ∧ rival false true false true = false) ∧
    (∃ a b c d : Bool, a = true ∧ c = false ∧ d = true ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true false false true = false ∧ rival true false false true = false) ∧
    (∃ a b c d : Bool, a = true ∧ b = true ∧ d = true ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true true true true = true ∧ rival true true true true = true) ∧
    (∃ a b c d : Bool, a = true ∧ b = true ∧ c = false ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true true false false = false ∧ rival true true false false = false) ∧
    (∀ a b c d : Bool, c = false → d = false → (positive a b c d = false ∧ rival a b c d = false)) ∧
    (∃ a b c d : Bool, d = false ∧ ¬(positive a b c d = false ∧ rival a b c d = false)) ∧
    (positive true true true false = true ∧ rival true true true false = true) ∧
    (∃ a b c d : Bool, c = false ∧ ¬(positive a b c d = false ∧ rival a b c d = false)) ∧
    (positive true true false true = true ∧ rival true true false true = false) := by
  have partition : ∀ a b c d : Bool, positive a b c d ≠ negative a b c d ∧ rival a b c d ≠ excluded a b c d := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b c d
    exact separate (partition a b c d).1 (partition a b c d).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2723.check
end M2723

namespace M2729





def positive (a b : Bool) := (a && (!b))
def negative (a b : Bool) := ((!a) || b)
def rival (a b : Bool) := false
def excluded (a b : Bool) := true

theorem check :
    (∀ a b : Bool, Test (positive a b) (negative a b) (rival a b) (excluded a b)) ∧
    (∃ a b : Bool, positive a b ≠ rival a b) ∧
    AtPoint (positive true false) (negative true false) (rival true false) (excluded true false) true false ∧
    AtPoint (positive true true) (negative true true) (rival true true) (excluded true true) false false ∧
    (∀ a b : Bool, a = true → b = false → (positive a b = true ∧ rival a b = false)) ∧
    (∃ a b : Bool, b = false ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive false false = false ∧ rival false false = false) ∧
    (∃ a b : Bool, a = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive true true = false ∧ rival true true = false) ∧
    (∀ a b : Bool, b = true → (positive a b = false ∧ rival a b = false)) ∧
    (∃ a b : Bool, ¬(positive a b = false ∧ rival a b = false)) ∧
    (positive true false = true ∧ rival true false = false) := by
  have partition : ∀ a b : Bool, positive a b ≠ negative a b ∧ rival a b ≠ excluded a b := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b
    exact separate (partition a b).1 (partition a b).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2729.check
end M2729

namespace M2738






def positive (a b c : Bool) := ((a && b) && c)
def negative (a b c : Bool) := (((!a) || (!b)) || (!c))
def rival (a b c : Bool) := (a && b)
def excluded (a b c : Bool) := ((!a) || (!b))

theorem check :
    (∀ a b c : Bool, Test (positive a b c) (negative a b c) (rival a b c) (excluded a b c)) ∧
    (∃ a b c : Bool, positive a b c ≠ rival a b c) ∧
    AtPoint (positive true true false) (negative true true false) (rival true true false) (excluded true true false) false true ∧
    AtPoint (positive true true true) (negative true true true) (rival true true true) (excluded true true true) true true ∧
    (∀ a b c : Bool, a = true → b = true → c = false → (positive a b c = false ∧ rival a b c = true)) ∧
    (∃ a b c : Bool, b = true ∧ c = false ∧ ¬(positive a b c = false ∧ rival a b c = true)) ∧
    (positive false true false = false ∧ rival false true false = false) ∧
    (∃ a b c : Bool, a = true ∧ c = false ∧ ¬(positive a b c = false ∧ rival a b c = true)) ∧
    (positive true false false = false ∧ rival true false false = false) ∧
    (∃ a b c : Bool, a = true ∧ b = true ∧ ¬(positive a b c = false ∧ rival a b c = true)) ∧
    (positive true true true = true ∧ rival true true true = true) ∧
    (∀ a b c : Bool, a = true → b = true → c = true → (positive a b c = true ∧ rival a b c = true)) ∧
    (∃ a b c : Bool, b = true ∧ c = true ∧ ¬(positive a b c = true ∧ rival a b c = true)) ∧
    (positive false true true = false ∧ rival false true true = false) ∧
    (∃ a b c : Bool, a = true ∧ c = true ∧ ¬(positive a b c = true ∧ rival a b c = true)) ∧
    (positive true false true = false ∧ rival true false true = false) ∧
    (∃ a b c : Bool, a = true ∧ b = true ∧ ¬(positive a b c = true ∧ rival a b c = true)) ∧
    (positive true true false = false ∧ rival true true false = true) := by
  have partition : ∀ a b c : Bool, positive a b c ≠ negative a b c ∧ rival a b c ≠ excluded a b c := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b c
    exact separate (partition a b c).1 (partition a b c).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2738.check
end M2738

namespace M2748





def positive (a b : Bool) := (a && b)
def negative (a b : Bool) := ((!a) || (!b))
def rival (a b : Bool) := false
def excluded (a b : Bool) := true

theorem check :
    (∀ a b : Bool, Test (positive a b) (negative a b) (rival a b) (excluded a b)) ∧
    (∃ a b : Bool, positive a b ≠ rival a b) ∧
    AtPoint (positive true true) (negative true true) (rival true true) (excluded true true) true false ∧
    AtPoint (positive true false) (negative true false) (rival true false) (excluded true false) false false ∧
    (∀ a b : Bool, a = true → b = true → (positive a b = true ∧ rival a b = false)) ∧
    (∃ a b : Bool, b = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive false true = false ∧ rival false true = false) ∧
    (∃ a b : Bool, a = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive true false = false ∧ rival true false = false) ∧
    (∀ a b : Bool, b = false → (positive a b = false ∧ rival a b = false)) ∧
    (∃ a b : Bool, ¬(positive a b = false ∧ rival a b = false)) ∧
    (positive true true = true ∧ rival true true = false) := by
  have partition : ∀ a b : Bool, positive a b ≠ negative a b ∧ rival a b ≠ excluded a b := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b
    exact separate (partition a b).1 (partition a b).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2748.check
end M2748

namespace M2755





def positive (a b : Bool) := ((!a) && (!b))
def negative (a b : Bool) := (a || b)
def rival (a b : Bool) := ((!a) || (!b))
def excluded (a b : Bool) := (a && b)

theorem check :
    (∀ a b : Bool, Test (positive a b) (negative a b) (rival a b) (excluded a b)) ∧
    (∃ a b : Bool, positive a b ≠ rival a b) ∧
    AtPoint (positive false true) (negative false true) (rival false true) (excluded false true) false true ∧
    AtPoint (positive false false) (negative false false) (rival false false) (excluded false false) true true ∧
    (∀ a b : Bool, a = false → b = true → (positive a b = false ∧ rival a b = true)) ∧
    (∃ a b : Bool, b = true ∧ ¬(positive a b = false ∧ rival a b = true)) ∧
    (positive true true = false ∧ rival true true = false) ∧
    (∃ a b : Bool, a = false ∧ ¬(positive a b = false ∧ rival a b = true)) ∧
    (positive false false = true ∧ rival false false = true) ∧
    (∀ a b : Bool, a = false → b = false → (positive a b = true ∧ rival a b = true)) ∧
    (∃ a b : Bool, b = false ∧ ¬(positive a b = true ∧ rival a b = true)) ∧
    (positive true false = false ∧ rival true false = true) ∧
    (∃ a b : Bool, a = false ∧ ¬(positive a b = true ∧ rival a b = true)) ∧
    (positive false true = false ∧ rival false true = true) := by
  have partition : ∀ a b : Bool, positive a b ≠ negative a b ∧ rival a b ≠ excluded a b := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b
    exact separate (partition a b).1 (partition a b).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2755.check
end M2755

namespace M2761






def positive (a b c : Bool) := (((!a) || b) && (!c))
def negative (a b c : Bool) := ((a && (!b)) || c)
def rival (a b c : Bool) := ((!a) && (!c))
def excluded (a b c : Bool) := (a || c)

theorem check :
    (∀ a b c : Bool, Test (positive a b c) (negative a b c) (rival a b c) (excluded a b c)) ∧
    (∃ a b c : Bool, positive a b c ≠ rival a b c) ∧
    AtPoint (positive true true false) (negative true true false) (rival true true false) (excluded true true false) true false ∧
    AtPoint (positive true false false) (negative true false false) (rival true false false) (excluded true false false) false false ∧
    (∀ a b c : Bool, a = true → b = true → c = false → (positive a b c = true ∧ rival a b c = false)) ∧
    (∃ a b c : Bool, b = true ∧ c = false ∧ ¬(positive a b c = true ∧ rival a b c = false)) ∧
    (positive false true false = true ∧ rival false true false = true) ∧
    (∃ a b c : Bool, a = true ∧ c = false ∧ ¬(positive a b c = true ∧ rival a b c = false)) ∧
    (positive true false false = false ∧ rival true false false = false) ∧
    (∃ a b c : Bool, a = true ∧ b = true ∧ ¬(positive a b c = true ∧ rival a b c = false)) ∧
    (positive true true true = false ∧ rival true true true = false) ∧
    (∀ a b c : Bool, a = true → b = false → (positive a b c = false ∧ rival a b c = false)) ∧
    (∃ a b c : Bool, b = false ∧ ¬(positive a b c = false ∧ rival a b c = false)) ∧
    (positive false false false = true ∧ rival false false false = true) ∧
    (∃ a b c : Bool, a = true ∧ ¬(positive a b c = false ∧ rival a b c = false)) ∧
    (positive true true false = true ∧ rival true true false = false) := by
  have partition : ∀ a b c : Bool, positive a b c ≠ negative a b c ∧ rival a b c ≠ excluded a b c := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b c
    exact separate (partition a b c).1 (partition a b c).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2761.check
end M2761

namespace M2764







def positive (a b c d : Bool) := ((a && (!c)) && (!d))
def negative (a b c d : Bool) := (((!a) || c) || d)
def rival (a b c d : Bool) := (((a && b) && (!c)) && (!d))
def excluded (a b c d : Bool) := ((((!a) || (!b)) || c) || d)

theorem check :
    (∀ a b c d : Bool, Test (positive a b c d) (negative a b c d) (rival a b c d) (excluded a b c d)) ∧
    (∃ a b c d : Bool, positive a b c d ≠ rival a b c d) ∧
    AtPoint (positive true false false false) (negative true false false false) (rival true false false false) (excluded true false false false) true false ∧
    AtPoint (positive true false true false) (negative true false true false) (rival true false true false) (excluded true false true false) false false ∧
    (∀ a b c d : Bool, a = true → b = false → c = false → d = false → (positive a b c d = true ∧ rival a b c d = false)) ∧
    (∃ a b c d : Bool, b = false ∧ c = false ∧ d = false ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive false false false false = false ∧ rival false false false false = false) ∧
    (∃ a b c d : Bool, a = true ∧ c = false ∧ d = false ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true true false false = true ∧ rival true true false false = true) ∧
    (∃ a b c d : Bool, a = true ∧ b = false ∧ d = false ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true false true false = false ∧ rival true false true false = false) ∧
    (∃ a b c d : Bool, a = true ∧ b = false ∧ c = false ∧ ¬(positive a b c d = true ∧ rival a b c d = false)) ∧
    (positive true false false true = false ∧ rival true false false true = false) ∧
    (∀ a b c d : Bool, c = true → (positive a b c d = false ∧ rival a b c d = false)) ∧
    (∃ a b c d : Bool, ¬(positive a b c d = false ∧ rival a b c d = false)) ∧
    (positive true false false false = true ∧ rival true false false false = false) := by
  have partition : ∀ a b c d : Bool, positive a b c d ≠ negative a b c d ∧ rival a b c d ≠ excluded a b c d := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b c d
    exact separate (partition a b c d).1 (partition a b c d).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2764.check
end M2764

namespace M2768B





def positive (a b : Bool) := (a && (!b))
def negative (a b : Bool) := ((!a) || b)
def rival (a b : Bool) := false
def excluded (a b : Bool) := true

theorem check :
    (∀ a b : Bool, Test (positive a b) (negative a b) (rival a b) (excluded a b)) ∧
    (∃ a b : Bool, positive a b ≠ rival a b) ∧
    AtPoint (positive true false) (negative true false) (rival true false) (excluded true false) true false ∧
    AtPoint (positive true true) (negative true true) (rival true true) (excluded true true) false false ∧
    (∀ a b : Bool, a = true → b = false → (positive a b = true ∧ rival a b = false)) ∧
    (∃ a b : Bool, b = false ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive false false = false ∧ rival false false = false) ∧
    (∃ a b : Bool, a = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive true true = false ∧ rival true true = false) ∧
    (∀ a b : Bool, b = true → (positive a b = false ∧ rival a b = false)) ∧
    (∃ a b : Bool, ¬(positive a b = false ∧ rival a b = false)) ∧
    (positive true false = true ∧ rival true false = false) := by
  have partition : ∀ a b : Bool, positive a b ≠ negative a b ∧ rival a b ≠ excluded a b := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b
    exact separate (partition a b).1 (partition a b).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2768B.check
end M2768B

namespace M2771





def positive (a b : Bool) := (a && b)
def negative (a b : Bool) := ((!a) || (!b))
def rival (a b : Bool) := false
def excluded (a b : Bool) := true

theorem check :
    (∀ a b : Bool, Test (positive a b) (negative a b) (rival a b) (excluded a b)) ∧
    (∃ a b : Bool, positive a b ≠ rival a b) ∧
    AtPoint (positive true true) (negative true true) (rival true true) (excluded true true) true false ∧
    AtPoint (positive true false) (negative true false) (rival true false) (excluded true false) false false ∧
    (∀ a b : Bool, a = true → b = true → (positive a b = true ∧ rival a b = false)) ∧
    (∃ a b : Bool, b = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive false true = false ∧ rival false true = false) ∧
    (∃ a b : Bool, a = true ∧ ¬(positive a b = true ∧ rival a b = false)) ∧
    (positive true false = false ∧ rival true false = false) ∧
    (∀ a b : Bool, b = false → (positive a b = false ∧ rival a b = false)) ∧
    (∃ a b : Bool, ¬(positive a b = false ∧ rival a b = false)) ∧
    (positive true true = true ∧ rival true true = false) := by
  have partition : ∀ a b : Bool, positive a b ≠ negative a b ∧ rival a b ≠ excluded a b := by decide
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro a b
    exact separate (partition a b).1 (partition a b).2
  · decide
  · decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
#print axioms BoundaryC.M2771.check
end M2771

end BoundaryC
