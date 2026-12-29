import Dogma.CappedRemedy



set_option autoImplicit false
namespace Dogma.Redress.Cap.Statute

def Restricts (e : Entry) (s : Option Law) :=
  ∃ u,selected e s=some u ∧ ((u.actualOnly=true ∧ 0<e.profit) ∨
    ∃ k,u.upper=some k ∧ k<full e)

theorem strict (e s) : statutory e s<full e ↔ Restricts e s := by
  cases h : selected e s with
  | none => simp [statutory,h,Restricts]
  | some u =>
    simp [statutory,h,Restricts]
    cases u.upper <;> cases u.actualOnly <;> simp [full] <;> first | omega | (rw [Nat.min_def]; split <;> omega)

theorem equals (e s) : statutory e s=full e ↔ ¬Restricts e s := by
  have z := maximum e s
  rw [←strict]
  omega

def possible (e : Entry) (s : Law) (w : Evidence) :=
  w.options.map fun b => (b, statutory e (if b then some s else none))

theorem variants (e s w b n) :
    (b,n)∈possible e s w ↔
      w.allows b=true ∧ statutory e (if b then some s else none)=n := by
  simp only [possible,List.mem_map,Evidence.option_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,h,rfl,j⟩ => ⟨h,j⟩,fun ⟨h,j⟩ => ⟨b,h,rfl,j⟩⟩

theorem different (e s) : statutory e (some s) ≠ statutory e none ↔
    Restricts e (some s) := by
  have q : statutory e none=full e := rfl
  rw [q,Ne,equals,Classical.not_not]

theorem applied (u v a t l r e s c d n)
    (h : payable u v a t l r e s c d=some n)
    (k : full e≤c.cap) :
    n≤l.units ∧ (n<l.units ↔ Restricts e s) := by
  obtain ⟨_,m,_,_,_,q,_⟩ := (payable_iff ..).mp h
  rw [floor e s c r t (Nat.le_trans (maximum ..) k)] at q
  rw [←q,m]
  exact ⟨maximum ..,strict ..⟩

theorem policy (e s w x y) :
    possible {e with publicNeed:=x,highRisk:=y} s w=possible e s w := rfl

end Dogma.Redress.Cap.Statute
