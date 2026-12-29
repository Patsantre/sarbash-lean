import Dogma.EarnestVariations
set_option autoImplicit false
namespace Dogma.Earnest.Right.Clause
open Paper (Folder)

def all : List (Base × IntentFinding) :=
  [(.original,.absence),(.reduced,.absence),(.original,.intentional),(.reduced,.intentional)]

theorem exhaustive (k i) : (k,i) ∈ all ↔ k≠.openQuestion ∧ i≠.unknown := by
  cases k <;> cases i <;> decide



def variants (x : Folder) (b : Incident) (moment t d : Moment) (p : Pact)
    (r : Scope) (basisOf : Base) (fact : IntentFinding) :=
  let cases' := all.filter fun u =>
    (basisOf==.openQuestion || basisOf==u.1) && (fact==.unknown || fact==u.2)
  cases'.map fun u => (u.1,u.2,altered x b moment t d p r u.1 u.2)

theorem routes (x b moment t d p r basisOf fact k i y) :
    (k,i,y) ∈ variants x b moment t d p r basisOf fact ↔
    k≠.openQuestion ∧ i≠.unknown ∧ (basisOf=.openQuestion ∨ basisOf=k) ∧
    (fact=.unknown ∨ fact=i) ∧ altered x b moment t d p r k i=y := by
  simp only [variants,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,c⟩,⟨h,u,v⟩,rfl,rfl,g⟩
    exact ⟨((exhaustive ..).mp h).1,((exhaustive ..).mp h).2,u,v,g⟩
  · rintro ⟨hk,hi,u,v,g⟩
    exact ⟨(k,i),⟨(exhaustive ..).mpr ⟨hk,hi⟩,u,v⟩,rfl,rfl,g⟩

theorem determined (s h l n) (pos : 0<h) :
    schedule s (2*h) l .author .openQuestion true .absence .half=some (splitCash s (2*h) h,n) ↔
      l-2*h=n ∧ l-h=n := by
  rw [half _ _ _ _ _ _ _ _ pos]
  simp [basis,certain]

theorem difference (s h l) (pos : 0<h) :
    schedule s (2*h) l .author .original true .absence .half≠
    schedule s (2*h) l .author .reduced true .absence .half ↔ h<l := by
  have a : schedule s (2*h) l .author .original true .absence .half=
      some (splitCash s (2*h) h,l-2*h) :=
    (half _ _ _ _ _ _ _ _ pos).mpr ⟨rfl,.inr rfl,rfl⟩
  have c : schedule s (2*h) l .author .reduced true .absence .half=
      some (splitCash s (2*h) h,l-h) :=
    (half _ _ _ _ _ _ _ _ pos).mpr ⟨rfl,.inr rfl,rfl⟩
  simp [a,c];omega
end Dogma.Earnest.Right.Clause
