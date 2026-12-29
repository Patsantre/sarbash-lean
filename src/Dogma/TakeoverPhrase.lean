import Dogma.AssumptionWordOrder


set_option autoImplicit false
namespace Dogma.Assumption.Word.Phrase
abbrev Possibility := Option Status
def options : List Possibility := [some .both,some .secondary,some .released,none]
def answers (v : View) (s f : Bool) :=
  options.filter fun p => !fires v s f || p==some .both

theorem condition (v s f) (p : Possibility) :
    p ∈ answers v s f ↔ (Antecedent s f v → p=some .both) := by
  have member : p∈options := by cases p with
    | none => decide
    | some x => cases x <;> decide
  rw [← print]
  cases e : fires v s f <;> simp [answers,List.mem_filter,e,member]

theorem requires (v s f) :
    (∀ p ∈ answers v s f, p=some .both) ↔ Antecedent s f v := by
  constructor
  · intro h
    by_cases yes : fires v s f=true
    · exact (print ..).mp yes
    have no : none ∈ answers v s f := (condition ..).mpr (fun i => (yes ((print ..).mpr i)).elim)
    cases h none no
  intro u p h
  exact (condition ..).mp h u

def respects (s f : Bool) (p : Possibility) :=
  if p=some .secondary then s && !f else
  if p=some .released then f && !s else !s && !f

theorem fixed (s f) (p : Possibility) :
    respects s f p=true ↔ (p=some .secondary ↔ s=true) ∧ (p=some .released ↔ f=true) := by
  cases p with
  | none => cases s <;> cases f <;> decide
  | some x => cases x <;> cases s <;> cases f <;> decide

def openList (v s f) := (answers v s f).filter (respects s f)
theorem known (v s f p) :
    some p ∈ openList v s f ↔ p ∈ effects v s f := by
  simp [openList,List.mem_filter,condition,fixed,mode_iff,compatible,and_comm]

theorem other (v s f) :
    none ∈ openList v s f ↔ v=.exclusive ∧ s=false ∧ f=false := by
  cases v <;> cases s <;> cases f <;> decide

theorem which (v s f) :
    openList v s f=[some .both] ↔ v≠.exclusive ∧ s=false ∧ f=false := by
  cases v <;> cases s <;> cases f <;> decide

theorem test :
    answers .exclusive false false=options ∧
    openList .exclusive false false=[some .both,none] ∧
    effects .exclusive false false=[.both] ∧
    answers .context false false=[some .both] ∧
    answers .inclusive false false=[some .both] ∧
    answers .inclusive true false=[some .both] ∧
    answers .exclusive true false=[some .both] ∧
    openList .inclusive true false=[] ∧
    openList .context true false=[some .secondary] ∧
    answers .inclusive true true=options ∧
    openList .inclusive true true=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Word.Phrase
