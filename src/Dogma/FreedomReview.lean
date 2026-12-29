import Dogma.Freedom
set_option autoImplicit false
namespace Dogma.Freedom

structure Answer where
  general : Option Bool
  commerce : Option (Option Bool)
  derivesBoth : Bool
  deriving Repr, DecidableEq

variable {α : Type} [DecidableEq α]

def review (d : Dossier α) : Option Answer :=
  if d.checks.all (fun x => x.first.through x.last) then
    some ⟨conclusion d .right,economic d,both d⟩
  else none

def Coherent (d : Dossier α) := ∀ x∈d.checks, x.first.through x.last=true

def Allowed (d : Dossier α) (k : Aspect) (r : Option Bool) : Prop :=
  match r with
  | some true => Respected d k
  | some false => Invaded d k
  | none => ¬ Respected d k ∧ ¬ Invaded d k

theorem status (d : Dossier α) k r :
    conclusion d k=r ↔ Allowed d k r := by
  rcases r with _|⟨_|_⟩
  · exact unresolved d k
  · exact obstacle d k
  · exact liberty d k

def Economic (d : Dossier α) : Option (Option Bool) → Prop
 | none => d.request.economic=false
 | some r => d.request.economic=true ∧ Allowed d .sphere r

theorem particular (d : Dossier α) (s) :
    economic d=s ↔ Economic d s := by
  cases s <;> cases e : d.request.economic <;> simp [economic,Economic,e,status]

def Permitted (d : Dossier α) (r : Answer) : Prop :=
  Coherent d ∧ Allowed d .right r.general ∧ Economic d r.commerce ∧
  (r.derivesBoth=true ↔
    Respected d .right ∧ d.request.economic=true ∧ Respected d .sphere)

theorem exact_answer (d : Dossier α) (r) :
    review d=some r ↔ Permitted d r := by
  rcases r with ⟨s,t,v⟩
  simp only [review,Permitted,Coherent,List.all_eq_true,←status,←particular,←common]
  split
  · next h => cases b : both d <;> cases v <;> simp [b,and_assoc] <;> exact fun _ _ => h
  · next h => simp only [h,false_and]

theorem malformed (d : Dossier α) :
    review d=none ↔ ∃ x∈d.checks, x.first.through x.last=false := by
  simp [review,List.all_eq_true]

theorem reachable (d : Dossier α) :
    (∃ r, Permitted d r) ↔ Coherent d := by
  constructor
  · rintro ⟨r,h⟩; exact h.1
  · intro h
    refine ⟨⟨conclusion d .right,economic d,both d⟩,h,
       (status ..).mp rfl,(particular ..).mp rfl,common d⟩

end Dogma.Freedom
