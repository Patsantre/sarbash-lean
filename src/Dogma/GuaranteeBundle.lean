import Dogma.GuaranteeInspection


set_option autoImplicit false
namespace Dogma.Guarantee.Call.Bundle
open Obligations.IndependentGuarantee.Presentation
abbrev Need := Requirement Key

inductive Pick (r : Need) : List Annexure → List Annexure → Prop
  | front {a xs} : appears a r=true → Pick r (a::xs) xs
  | skip {a xs ys} : Pick r xs ys → Pick r (a::xs) (a::ys)

def take (r : Need) : List Annexure → List (List Annexure)
  | [] => []
  | a::xs => (if appears a r then [xs] else []) ++ (take r xs).map (a::·)

private theorem app {α : Type} (y : α) (xs ys : List α) :
    y ∈ xs++ys ↔ y ∈ xs ∨ y ∈ ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem take_iff (r xs ys) : ys ∈ take r xs ↔ Pick r xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · simp [take]
    · intro h; cases h
  | cons a xs ih =>
    rw [take,app,List.mem_map]
    constructor
    · rintro (p|⟨xs',p,rfl⟩)
      · split at p
        · next h =>
            have e : ys=xs := by simpa using p
            subst ys
            exact .front h
        · simp at p
      · exact .skip ((ih _).mp p)
    · intro h
      cases h with
      | front e => exact .inl (by simp [e])
      | skip e => exact .inr ⟨_,(ih _).mpr e,rfl⟩

inductive Fits : List Need → List Annexure → Prop
  | nil {xs} : Fits [] xs
  | cons {r rs xs ys} : Pick r xs ys → Fits rs ys → Fits (r::rs) xs

def covers : List Need → List Annexure → Bool
  | [],_ => true
  | r::rs,xs => (take r xs).any (covers rs)

theorem covers_iff (rs xs) : covers rs xs=true ↔ Fits rs xs := by
  induction rs generalizing xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons r rs ih =>
    rw [covers,List.any_eq_true]
    constructor
    · rintro ⟨ys,p,q⟩
      exact .cons ((take_iff ..).mp p) ((ih _).mp q)
    · intro h
      cases h with
      | cons p q => exact ⟨_,(take_iff ..).mpr p,(ih _).mpr q⟩

theorem one_less (r xs ys) (p : Pick r xs ys) : xs.length=ys.length+1 := by
  induction p with
  | front => rfl
  | skip _ ih => simp [ih]
theorem count (rs xs) (p : Fits rs xs) : rs.length ≤ xs.length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons e _ ih => rw [one_less _ _ _ e];exact Nat.succ_le_succ ih
end Dogma.Guarantee.Call.Bundle
