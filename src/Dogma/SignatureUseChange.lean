import Dogma.SignatureUseCriteria
set_option autoImplicit false

namespace Dogma.Faith.Negotiations.SignatureUse
open Interest (File Admissible)



def setGain (f : File) (b : Bool) : File :=
  {f with reading := f.reading.map fun y =>
    {y with ownAdvantage := Evidence.ofOption (some b)}}

theorem realized_setGain (f : File) (b : Bool) : realized (setGain f b) = realized f := by
  cases g : f.accepted <;> cases y : f.reading <;>
    simp only [realized, setGain, y, g, Option.map, Interest.contract] <;> rfl

theorem acts_setGain (f : File) (b : Bool) : acts (setGain f b) = acts f := by
  cases y : f.reading <;> simp [acts, setGain, y]

theorem drafts_setGain (f : File) (s b : Bool) :
    (evaluate (setGain f b) s).map drafts = (evaluate f s).map drafts := by
  rw [draft_projection, draft_projection, acts_setGain]
  rfl

theorem allowed_setGain (f : File) (b a : Bool) :
    Allowed (setGain f b) a ↔ a = (realized f && b) := by
  rw [Allowed, ← realized_iff, realized_setGain]
  cases y : f.reading with
  | none =>
    cases g : f.accepted <;> simp [realized, g, y]
  | some y₀ =>
    cases realized f <;> cases b <;>
      simp [setGain, y, Evidence.ofOption, Evidence.allows]



theorem setGain_iff (f : File) (s h b : Bool) (d : Findings) (r : Bool) (v : Outcome) :
    Together (setGain f b) s h d r v ↔
      Admissible f ∧ f.clause.intention.allows h = true ∧
      d = draftOf f s h ∧ r = realized f ∧ v = outcome f s h (realized f && b) := by
  have lit : draftOf (setGain f b) s h = draftOf f s h := by
    unfold draftOf cited
    rw [acts_setGain]
    rfl
  rw [together_iff, allowed_setGain, lit, realized_setGain]
  constructor
  · rintro ⟨ok, ph, pa, hd, hr, hv⟩
    rw [pa] at hv
    exact ⟨ok, ph, hd, hr, hv⟩
  · rintro ⟨ok, ph, hd, hr, rfl⟩
    exact ⟨ok, ph, rfl, hd, hr, rfl⟩

private theorem changed_invoke (f : File) (s h : Bool) :
    (outcome f s h (realized f)).accepted.invoke ≠ (outcome f s h false).accepted.invoke ↔
      f.clause.ambiguous = true ∧ h = true ∧ Realized f := by
  have off : (outcome f s h false).accepted.invoke = false := by
    simp [outcome, judge, abuse]
  rw [off, Ne, Bool.not_eq_false]
  simp only [outcome, after_iff, Negotiations.trap_iff, Interest.contract_iff, realized_iff]
  exact ⟨fun w => ⟨w.1.1, w.1.2, w.2.2⟩,
    fun w => ⟨⟨w.1, w.2.1⟩, w.2.2.1, w.2.2⟩⟩



theorem switch_iff (f : File) (s h : Bool) :
    (∃ d r yes no, Together (setGain f true) s h d r yes ∧
      Together (setGain f false) s h d r no ∧ yes.accepted.invoke ≠ no.accepted.invoke) ↔
    Admissible f ∧ f.clause.intention.allows h = true ∧
      f.clause.ambiguous = true ∧ h = true ∧ Realized f := by
  simp only [setGain_iff, Bool.and_true, Bool.and_false]
  constructor
  · rintro ⟨_, _, _, _, ⟨ok, ph, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ne⟩
    exact ⟨ok, ph, (changed_invoke ..).mp ne⟩
  · rintro ⟨ok, ph, use⟩
    exact ⟨_, _, _, _, ⟨ok, ph, rfl, rfl, rfl⟩, ⟨ok, ph, rfl, rfl, rfl⟩,
      (changed_invoke ..).mpr use⟩



theorem gap_setGain_iff (f : File) (s h b : Bool) :
    (∃ d r v, Together (setGain f b) s h d r v ∧ d.invoke ≠ v.accepted.invoke) ↔
    Admissible f ∧ f.clause.intention.allows h = true ∧
      f.clause.ambiguous = true ∧ h = true ∧ Cited f ∧ ¬ (Realized f ∧ b = true) := by
  have lit : Cited (setGain f b) ↔ Cited f := by
    rw [← cited_iff, ← cited_iff]
    unfold cited
    rw [acts_setGain]
    rfl
  have real : Realized (setGain f b) ↔ Realized f := by
    rw [← realized_iff, ← realized_iff, realized_setGain]
  have gap (d r v) (t : Together (setGain f b) s h d r v) :
      d.invoke ≠ v.accepted.invoke ↔
        f.clause.ambiguous = true ∧ h = true ∧ Cited f ∧ ¬ (Realized f ∧ b = true) := by
    have gain := (allowed_setGain ..).mp ((together_iff ..).mp t).2.2.1
    rw [invoke_gap t, lit, real, gain, Bool.and_eq_true, realized_iff,
      ← and_assoc (a := Realized f) (b := Realized f), and_self]
    rfl
  constructor
  · rintro ⟨d, r, v, t, diff⟩
    obtain ⟨ok, ph, _⟩ := (setGain_iff ..).mp t
    exact ⟨ok, ph, (gap d r v t).mp diff⟩
  · rintro ⟨ok, ph, facts⟩
    have t := (setGain_iff f s h b (draftOf f s h) (realized f)
      (outcome f s h (realized f && b))).mpr ⟨ok, ph, rfl, rfl, rfl⟩
    exact ⟨_, _, _, t, (gap _ _ _ t).mpr facts⟩

end Dogma.Faith.Negotiations.SignatureUse
