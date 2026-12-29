import Dogma.EdictExport
set_option autoImplicit false
namespace Dogma.Edict



def covers (b : Bond) (t : Moment) (i : Nat) (g : Order) :=
  valid g && g.target==b && g.binding && g.starts.through t && g.scope.covers i

def available (b : Bond) (t : Moment) (i : Nat) (acts : List Order) (xs : List Way) :=
  xs.filter fun x => physical b x && acts.all fun g => !covers b t i g || !bars g x

theorem jointly (b t i gs xs x) :
    x ∈ available b t i gs xs ↔ x ∈ xs ∧ physical b x=true ∧
      ∀ g ∈ gs, covers b t i g=true → bars g x=false := by
  have v (a d : Bool) : (!a || !d)=true ↔ (a=true → d=false) := by cases a <;> cases d <;> decide
  simp only [available,List.mem_filter,Bool.and_eq_true,List.all_eq_true,v]

theorem duplicate (b t i gs xs x) :
    x ∈ available b t i (gs++gs) xs ↔ x ∈ available b t i gs xs := by
  simp only [jointly,Joint.append,or_self]

inductive Access where | unavailable | legal | restricted | missing
  deriving Repr, DecidableEq



def access (b : Bond) (t : Moment) (i : Nat) (gs : List Order) (xs : List Way)
    (complete : Bool) :=
  if !(available b t i gs xs).isEmpty then Access.legal
  else if !complete then .missing else if xs.any (physical b) then .restricted else .unavailable

theorem denial (b t i gs xs c) :
    access b t i gs xs c=.restricted ↔
      (∀ x ∈ xs, physical b x=true → ∃ g ∈ gs, covers b t i g=true ∧ bars g x=true) ∧
      c=true ∧ ∃ x ∈ xs,physical b x=true := by
  have empty : (available b t i gs xs).isEmpty=true ↔
      ∀ x ∈ xs,physical b x=true → ∃ g ∈ gs, covers b t i g=true ∧ bars g x=true := by
    have no (ys : List Way) : ys.isEmpty=true ↔ ∀ y,y ∉ ys := by
      cases ys with
      | nil => simp [List.isEmpty]
      | cons a l =>
        refine ⟨(fun h => by cases h),?_⟩;intro w;exact False.elim (w a (List.mem_cons_self _ _))
    rw [no]
    simp only [jointly,not_and]
    constructor
    · intro w x h p
      apply Classical.byContradiction;intro k
      apply w x h p
      intro g y u
      cases d : bars g x
      · rfl
      · exact False.elim (k ⟨g,y,u,d⟩)
    · rintro w x h p ok
      obtain ⟨g,y,u,d⟩ := w x h p
      rw [ok g y u] at d;cases d
  rw [←empty,←List.any_eq_true]
  cases k : (available b t i gs xs).isEmpty <;> cases c <;> cases u : xs.any (physical b) <;>
    simp [access,k,u]

namespace Export
def inland := {order with id:=42,territory:=7}
theorem noCommon :
    stage order [route,via] []=.unaffected ∧ stage inland [route,via] []=.unaffected ∧
    access goods (day 11) 2 [order,inland] [route,via] true=.restricted ∧
    access goods (day 11) 2 [order] [route,via] true=.legal ∧
    access goods (day 11) 2 [inland] [route,via] true=.legal ∧
    access goods (day 11) 2 [order,inland] [route,via] false=.missing ∧
    access goods (day 11) 6 [order,inland] [route,via] true=.legal := by
  repeat' first | apply And.intro | rfl
end Export
end Dogma.Edict
