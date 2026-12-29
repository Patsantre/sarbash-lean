import Dogma.VenueCertainty
import Dogma.Relocation
set_option autoImplicit false
namespace Dogma.Venue.Existence

def Complete (v : Voice) (c : Case) : Prop :=
  match c.category with
  | .goods (.carriage origin _) => origin≠none
  | .bank offices _ => ∃ b∈offices,serves v c.claim.creditor b=true
  | _ => True

theorem completeness (v p c) : (∃ a,a∈fallback v p c) ↔ Complete v c := by
  cases h : c.category with
  | bank _ _ =>
    simp [fallback,h,Complete,List.mem_map,List.mem_filter]
    exact ⟨fun ⟨_,b,w,_⟩ => ⟨b,w⟩,fun ⟨b,w⟩ => ⟨b.site,b,w,rfl⟩⟩
  | immovable _ _ | cash | residual => simp [fallback,h,Complete]
  | goods r =>
    cases r with
    | carriage a _ => cases a <;> simp [fallback,h,Complete]
    | deliver _ => simp [fallback,h,Complete]
    | short b xs _ =>
      cases b <;> cases k : knownSites p c.born xs <;>
        simp [fallback,h,Complete,k,List.isEmpty]
      exact ⟨_,.inl rfl⟩

def Agreement (v : Voice) (m : Choice) (c : Case) :=
  m=.all → ∀ a b, Contains v c a → Contains v c b → a=b

theorem possible (v m p c) : (∃ a,a ∈ answers v m p c) ↔
    isKind c=true ∧ Agreement v m c ∧ ((∃ d,Contains v c d) ∨ Complete v c) := by
  constructor
  · rintro ⟨a,k⟩
    obtain ⟨⟨kind,r⟩,q⟩ := (answers_iff ..).mp k
    refine ⟨kind,(fun h i j x y => (q h i x).trans (q h j y).symm),?_⟩
    rcases r with h|⟨_,h⟩
    · exact .inl ⟨a,h⟩
    · exact .inr ((completeness ..).mp ⟨a,h⟩)
  · rintro ⟨kind,g,u⟩
    by_cases has : ∃ a, Contains v c a
    · obtain ⟨a,h⟩ := has
      exact ⟨a,(answers_iff ..).mpr ⟨⟨kind,.inl h⟩,fun q b k => g q b a k h⟩⟩
    · obtain ⟨a,h⟩ := (completeness v p c).mpr (u.resolve_left has)
      exact ⟨a,(answers_iff ..).mpr ⟨⟨kind,.inr ⟨has,h⟩⟩,
        fun _ b k => False.elim (has ⟨b,k⟩)⟩⟩

theorem stableKnowledge (v m c p q) :
    (∃ a,a ∈ answers v m p c) ↔ ∃ a,a ∈ answers v m q c := by
  rw [possible,possible]

open Certainty
theorem limits :
    place noBank=[] ∧ place (setAddress noBank 42)=[42] ∧
    place (carrier none)=[] ∧ place (carrier (some 31))=[31] ∧
    place twoSites=[33,34] ∧ definite [twoSites] 33=false ∧
    definite [oneSite] 33=true ∧
    place (setAddress delivered 41)=[] ∧
    answers .quote .alternative false (setAddress delivered 41)=[41,7] ∧
    changed .quote detour ⟨10,0⟩=false ∧ changed .quote freight ⟨10,0⟩=true := by decide

end Dogma.Venue.Existence
