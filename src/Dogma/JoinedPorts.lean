import Dogma.JoinedInquiryFields
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 3500000

namespace Dogma.Public
open Joined


theorem joinedReceipt (f : Events) :
    (evaluate (.joined f)).facts = f ∧
    (evaluate (.joined f)).status = f.gate ∧
    ((evaluate (.joined f)).status = .ready ↔ f.Admissible) ∧
    ((evaluate (.joined f)).answers = [] ↔ ¬ f.Admissible) := by
  refine ⟨rfl,rfl,f.supported,?_⟩
  change f.rows = [] ↔ _
  rw [f.noResult, Ne, f.supported]

namespace Casebook
open Joined.Payments

theorem payments (f : File) :
    evaluate (.payments f) = read f ∧
    (evaluate (.payments f)).old.input = f.events ∧
    (evaluate (.payments f)).old.refusal = reason f.events ∧
    (evaluate (.payments f)).inquiry = Backstop.status f.events.original f.defences :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem printed (f : File) (z : Line) (v : Amounts) :
    (z,v) ∈ ((evaluate (.payments f)).rows.map fun x => (x,amounts x)) ↔
      Backstop.Supported f.events f.defences z ∧ amounts z = v := by
  rw [List.mem_map, (payments f).1]
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact ⟨(exact f x).mp m,h⟩
  · rintro ⟨a,rfl⟩
    exact ⟨z,(exact f z).mpr a,rfl⟩

theorem denied (f : File) :
    (evaluate (.payments f)).rows = [] ↔ ¬ Regular f.events := by
  rw [(payments f).1, (refusal f).2.1, Ne, (refusal f).2.2]

theorem published (f : File) (v : Amounts) :
    compatible f v = true ↔
      ∃ z, (z,v) ∈ ((evaluate (.payments f)).rows.map fun x => (x,amounts x)) := by
  simp only [possible, printed]


theorem noSubstitution (z : Line) (d : Inquiry.Field) :
    ¬ (Inquiry.test [(d,none)] z = true ∧ Inquiry.test [(d,some 0)] z = true) := by
  rw [Inquiry.test_iff, Inquiry.test_iff]
  rintro ⟨a,b⟩
  have e : (none : Option Nat) = some 0 :=
    (a (d,none) (by simp)).symm.trans (b (d,some 0) (by simp))
  cases e

end Casebook
end Dogma.Public
