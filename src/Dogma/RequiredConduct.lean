import Dogma.SingleConformInput
set_option autoImplicit false
namespace Dogma.SingleConform.Instruction
open Standard Standard.Conform Quality





variable {α : Type}

def Required (v : Fallback) (qs : List (Question α)) (p : α → Prop) :=
  (∃ x, Meets v qs x) ∧ ∀ x, Meets v qs x → p x

theorem required_iff (v qs) (p : α → Prop) :
    Required v qs p ↔
    (∃ x, judge v qs x=.yes) ∧ ¬∃ x, judge v qs x=.yes ∧ ¬p x := by
  simp [Required,yes_iff]

theorem rule {v qs} {q : Question α} (m : q ∈ qs)
    (w : ∃ x, Meets v qs x) : Required v qs (Met v q) := ⟨w,fun _ a => a.2 q m⟩

theorem complete {v} {qs : List (Question α)} (h : ∃ q, q ∈ qs) :
    (∀ q ∈ qs, Required v qs (Met v q)) ↔ ∃ x, Meets v qs x := by
  obtain ⟨q,j⟩ := h
  exact ⟨fun r => (r q j).1,fun w _ m => rule m w⟩

theorem consistent {v qs} {p : α → Prop} (m : Required v qs p) :
    ¬ Required v qs (fun x => ¬ p x) := by
  obtain ⟨x,j⟩ := m.1
  exact fun k => k.2 x j (m.2 x j)

theorem strengthen {v qs rs} {p : α → Prop} (m : Required v qs p)
    (sub : ∀ q ∈ qs, q ∈ rs) (h : ∃ x, Meets v rs x) : Required v rs p :=
  ⟨h,fun x j => m.2 x ⟨m.1.elim fun _ a => a.1,
    fun q z => j.2 q (sub q z)⟩⟩



theorem forbidden {v qs} {x : α} (h : judge v qs x=.no) (w : ∃ y, Meets v qs y) :
    Required v qs (fun a => a ≠ x) ∧ ∃ q ∈ qs, Miss v q x := by
  refine ⟨⟨w,?_⟩,(no_iff ..).mp h⟩
  rintro _ h' rfl
  rw [(yes_iff ..).mpr h'] at h
  contradiction



theorem deviation (v qs) (x : α)
    (known : judge v qs x=.yes ∨ judge v qs x=.no) :
    ¬ Meets v qs x ↔ ∃ q ∈ qs, Miss v q x := by
  rw [←yes_iff,←no_iff]
  rcases known with h|h <;> simp [h]

def obligatory (v : Fallback) (qs : List (Question α)) (catalogue : List α)
    (p : α → Bool) :=
  let xs := catalogue.filter (fun x => judge v qs x==.yes)
  !xs.isEmpty && xs.all p

theorem ofCatalog (v qs) (xs : List α) (p : α → Bool)
    (cover : ∀ x, Meets v qs x → x ∈ xs) :
    obligatory v qs xs p=true ↔ Required v qs (fun x => p x=true) := by
  have mem (x : α) : x ∈ xs.filter (fun a => judge v qs a==.yes) ↔ Meets v qs x := by
    simp only [List.mem_filter,beq_iff_eq,yes_iff]
    exact ⟨And.right,fun h => ⟨cover x h,h⟩⟩
  have pop (ys : List α) : ys.isEmpty=false ↔ ∃ y, y ∈ ys := by
    cases ys with
    | nil => simp [List.isEmpty]
    | cons y ys => simp [List.isEmpty]; exact ⟨y,by simp⟩
  simp [obligatory,Required,pop,List.all_eq_true,mem]

end Dogma.SingleConform.Instruction
