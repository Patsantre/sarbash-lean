import Dogma.PluralExternal
set_option autoImplicit false
namespace Dogma.Plural.External.Order
open Active




inductive Prior (t : Moment) : List Letter → List Letter → Prop
  | nil : Prior t [] []
  | keep {e xs ys} : Prior t xs ys → Prior t (e::xs) (e::ys)
  | defer {e xs ys} : e.time=t → Prior t xs ys → Prior t (e::xs) ys

def ways (t : Moment) : List Letter → List (List Letter)
  | [] => [[]]
  | e::es =>
    let rest := ways t es
    rest.map (e::·) ++ (if e.time=t then rest else [])

private theorem both {α} (a : α) (xs ys : List α) : a∈xs++ys ↔ a∈xs ∨ a∈ys := by
  induction xs <;> simp_all [or_assoc]

theorem histories (t xs ys) : ys ∈ ways t xs ↔ Prior t xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; have eq : ys=[] := by simpa [ways] using h
      subst ys; exact .nil
    · intro h; cases h; simp [ways]
  | cons e es ih =>
    simp only [ways,both,List.mem_map]
    constructor
    · rintro (⟨q,r,rfl⟩|a)
      · exact .keep ((ih _).mp r)
      split at a
      · exact .defer (by assumption) ((ih _).mp a)
      · cases a
    · intro h
      cases h with
      | keep u => exact .inl ⟨_,(ih _).mpr u,rfl⟩
      | defer e u => exact .inr (by simp [e,(ih _).mpr u])

theorem existsOrder (t xs) : xs ∈ ways t xs := by
  rw [histories]
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keep ih

def agree (t : Moment) (xs : List Letter) (f : List Letter → Option Bool) :=
  if (ways t xs).all (fun y => f y==some true) then some true
  else if (ways t xs).all (fun y => f y==some false) then some false else none

theorem unanimous (t xs f b) : agree t xs f=some b ↔
    ∀ ys, Prior t xs ys → f ys=some b := by
  have all (u : Bool) : (ways t xs).all (fun y => f y==some u)=true ↔
      ∀ ys, Prior t xs ys → f ys=some u := by
    simp [List.all_eq_true,histories]
  have incompat (a : ∀ ys, Prior t xs ys → f ys=some true)
      (d : ∀ ys, Prior t xs ys → f ys=some false) : False := by
    have k := (histories ..).mp (existsOrder t xs)
    have l := (a _ k).symm.trans (d _ k)
    cases l
  rw [← all]
  cases a : (ways t xs).all (fun y => f y==some true) <;>
    cases c : (ways t xs).all (fun y => f y==some false) <;>
    cases b <;> simp only [agree,a,c] <;> first | decide | exact False.elim (incompat ((all _).mp a) ((all _).mp c))

end Dogma.Plural.External.Order
