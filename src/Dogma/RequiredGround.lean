import Dogma.RequiredConductTests




set_option autoImplicit false
namespace Dogma.SingleConform.Instruction.Basic
open Standard Standard.Conform
variable {α : Type} {v : Fallback} {qs : List (Question α)}

theorem obligation (w : ∃ x, Meets v qs x) (a : α) :
    judge v qs a=.yes ↔ ∀ p : α → Prop, Required v qs p → p a := by
  rw [yes_iff]
  exact ⟨fun h _ e => e.2 a h,fun h => h (Meets v qs) ⟨w,fun _ y => y⟩⟩

theorem concrete (w : ∃ x, Meets v qs x) (a : α) :
    judge v qs a=.no ↔ ∃ p : α → Prop, Required v qs p ∧ ¬p a := by
  constructor
  · intro h
    obtain ⟨q,m,d⟩ := (no_iff ..).mp h
    exact ⟨Met v q,rule m w,exclusive v q a d⟩
  · rintro ⟨p,h,n⟩
    obtain ⟨b,ex,all⟩ := w
    apply (determinate v qs a ex ?_).mpr (fun fit => n (h.2 a fit))
    intro q m
    obtain ⟨t,r,k,f⟩ := all q m
    exact ⟨t,r,k,has_content _ _ _ f⟩



theorem ground (w : ∃ x, Meets v qs x) (p : α → Prop) :
    Required v qs p ↔ ∀ x, ¬p x → ∃ q ∈ qs, Miss v q x := by
  constructor
  · exact fun h x n => (no_iff ..).mp ((concrete w x).mpr ⟨p,h,n⟩)
  · intro h
    refine ⟨w,fun x ok => ?_⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨q,m,d⟩ := h x n
    exact exclusive v q x d (ok.2 q m)

theorem noEmpty (bad : ¬ ∃ x, Meets v qs x) (p : α → Prop) :
    ¬ Required v qs p := fun m => bad m.1

open Dogma.SingleConform.Instruction.Tests (questionsFor terms delivery unknown impossible cut first origin)
theorem timing :
    (∃ x, Meets .jointly (questionsFor terms) x) ∧
    judge .jointly (questionsFor terms) (delivery 5 0)=.yes ∧
    judge .jointly (questionsFor terms) (delivery 5 1)=.no ∧
    (Quality.count terms (delivery 5 1) cut).openAmount=0 ∧
    judge .jointly (questionsFor unknown) (delivery 5 0)=.unknown ∧
    judge .jointly (questionsFor unknown) (delivery 5 1)=.no ∧
    (∀ p, ¬ Required .jointly (questionsFor impossible) p) := by
  refine ⟨⟨delivery 5 0,(yes_iff ..).mp rfl⟩,rfl,rfl,rfl,rfl,rfl,noEmpty ?_⟩
  rintro ⟨x,h⟩
  have bad : compatible .jointly impossible (lower origin first)=.yes :=
    (compatible_iff ..).mpr ⟨x,(yes_iff ..).mpr h⟩
  contradiction

end Dogma.SingleConform.Instruction.Basic
