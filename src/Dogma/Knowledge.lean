

set_option autoImplicit false
namespace Dogma

inductive Evidence where
  | unknown | yes | no | conflict
  deriving Repr, DecidableEq

namespace Evidence

def ofOption : Option Bool → Evidence
  | none => .unknown
  | some true => .yes
  | some false => .no

def allows : Evidence → Bool → Bool
  | .unknown, _ => true
  | .yes, b => b
  | .no, b => !b
  | .conflict, _ => false


def meet : Evidence → Evidence → Evidence
  | .unknown, e | e, .unknown => e
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .conflict

theorem meet_iff (e f : Evidence) (b : Bool) :
    (e.meet f).allows b = true ↔ e.allows b = true ∧ f.allows b = true := by
  cases e <;> cases f <;> cases b <;> decide

def options (e : Evidence) : List Bool := [false,true].filter e.allows

theorem option_iff (e : Evidence) (b : Bool) :
    b ∈ e.options ↔ e.allows b = true := by
  cases e <;> cases b <;> decide


def conclude {α : Type} (cases : List α) (answer : α → Bool) : Evidence :=
  match cases.any answer, cases.any (fun x => !(answer x)) with
  | true, true => .unknown
  | true, false => .yes
  | false, true => .no
  | false, false => .conflict

theorem conclude_iff {α : Type} (xs : List α) (ask : α → Bool) (b : Bool) :
    (conclude xs ask).allows b = true ↔ ∃ x ∈ xs, ask x = b := by
  have sy : (conclude xs ask).allows true = xs.any ask := by
    unfold conclude
    cases xs.any ask <;> cases xs.any (fun x => !(ask x)) <;> rfl
  have sn : (conclude xs ask).allows false = xs.any (fun x => !(ask x)) := by
    unfold conclude
    cases xs.any ask <;> cases xs.any (fun x => !(ask x)) <;> rfl
  cases b
  · rw [sn]
    simp [List.any_eq_true]
  · rw [sy, List.any_eq_true]

theorem certain_iff {α : Type} (xs : List α) (ask : α → Bool) :
    conclude xs ask = .yes ↔ (∃ x, x ∈ xs) ∧ ∀ x ∈ xs, ask x = true := by
  have pair (e : Evidence) :
      e = .yes ↔ e.allows true = true ∧ ¬ e.allows false = true := by
    cases e <;> decide
  rw [pair, conclude_iff, conclude_iff]
  constructor
  · rintro ⟨⟨x,h,_⟩,no⟩
    refine ⟨⟨x,h⟩,fun y m => ?_⟩
    cases k : ask y
    · exact False.elim (no ⟨y,m,k⟩)
    · rfl
  · rintro ⟨⟨x,h⟩,all⟩
    refine ⟨⟨x,h,all x h⟩,?_⟩
    rintro ⟨y,hy,k⟩
    rw [all y hy] at k
    cases k

end Evidence
end Dogma
