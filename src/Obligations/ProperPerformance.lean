import Obligations.DatedDuty






namespace Obligations.ProperPerformance

structure Standards (Issue Rule Tender : Type) where
  primary : Issue → Rule → Prop
  supplementary : Issue → Rule → Prop
  meets : Tender → Rule → Prop

variable {Issue Rule Tender : Type} (s : Standards Issue Rule Tender)

def Standards.Governs (i : Issue) (r : Rule) : Prop :=
  s.primary i r ∨ ((¬ ∃ binding, s.primary i binding) ∧ s.supplementary i r)

def Standards.Proper (t : Tender) : Prop :=
  ∀ i r, s.Governs i r → s.meets t r



theorem primaryControlsSameIssue (i : Issue) (binding r : Rule) (h : s.primary i binding) :
    s.Governs i r ↔ s.primary i r := by
  constructor
  · intro governs
    rcases governs with direct | fallback
    · exact direct
    · exact (fallback.1 ⟨binding, h⟩).elim
  · exact Or.inl



theorem fallbackFillsGap (i : Issue) (r : Rule) (gap : ¬ ∃ binding, s.primary i binding) :
    s.Governs i r ↔ s.supplementary i r := by
  exact ⟨fun h => h.elim (fun p => (gap ⟨r, p⟩).elim) And.right,
    fun supp => Or.inr ⟨gap, supp⟩⟩

theorem oneUnmetRequirement (i : Issue) (r : Rule) (t : Tender)
    (governs : s.Governs i r) (unmet : ¬ s.meets t r) : ¬ s.Proper t :=
  fun proper => unmet (proper i r governs)



def deadlineStandard (due : Nat) : Standards Unit Unit PerformanceEvent where
  primary := fun _ _ => True
  supplementary := fun _ _ => False
  meets := fun t _ => t.day ≤ due

theorem acceptingLateGoodsDoesNotCureDelay (due delivered : Nat) (late : due < delivered) :
    ¬ (deadlineStandard due).Proper ⟨delivered, true⟩ := by
  apply oneUnmetRequirement (deadlineStandard due) () () ⟨delivered, true⟩ (Or.inl trivial)
  exact Nat.not_le_of_lt late


def Timely {Party Act : Type} (d : DatedDuty Party Act) : Prop :=
  match d.history with
  | .pending => False
  | .fulfilled event => (deadlineStandard d.dueDay).Proper event

end Obligations.ProperPerformance
