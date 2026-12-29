import Dogma.SignatureUse
set_option autoImplicit false

namespace Dogma.Faith.Negotiations.SignatureUse
open Interest (File Admissible Entered contract advantage)


def Together (f : File) (s h : Bool) (d : Findings) (r : Bool) (v : Outcome) : Prop :=
  ∃ rows choices, evaluate f s = some rows ∧ ⟨h, d, r, choices⟩ ∈ rows ∧ v ∈ choices

theorem together_iff (f : File) (s h : Bool) (d : Findings) (r : Bool) (v : Outcome) :
    Together f s h d r v ↔
      Admissible f ∧ f.clause.intention.allows h = true ∧ Allowed f v.gain ∧
      d = draftOf f s h ∧ r = realized f ∧ v = outcome f s h v.gain := by
  cases ok : Interest.usable f with
  | false => simp [Together, evaluate, ← Interest.usable_iff, ok]
  | true =>
    constructor
    · rintro ⟨rows, choices, eq, mem, taken⟩
      simp only [evaluate, ok, if_true, Option.some.injEq] at eq
      subst rows
      obtain ⟨i, pi, hi⟩ := List.mem_map.mp mem
      simp only [row, Row.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      obtain ⟨a, pa, rfl⟩ := List.mem_map.mp taken
      exact ⟨(Interest.usable_iff _).mp ok, (Evidence.option_iff ..).mp pi,
        (advantage_iff ..).mp ((Evidence.option_iff ..).mp pa), rfl, rfl, rfl⟩
    · rintro ⟨_, ph, pa, rfl, rfl, ev⟩
      refine ⟨f.clause.intention.options.map (row f s), (advantage f).options.map
        (outcome f s h), by simp [evaluate, ok], ?_, ?_⟩
      · exact List.mem_map.mpr ⟨h, (Evidence.option_iff ..).mpr ph, rfl⟩
      · exact List.mem_map.mpr ⟨v.gain,
          (Evidence.option_iff ..).mpr ((advantage_iff ..).mpr pa), ev.symm⟩



structure Report (f : File) (s h : Bool) (sig act : Prop) (d : Findings) : Prop where
  trap : d.trap = true ↔ f.clause.ambiguous = true ∧ h = true
  signature : d.signature = true ↔ sig
  invoke : d.invoke = true ↔ f.clause.ambiguous = true ∧ h = true ∧ act
  against : d.against = true ↔ sig ∧ f.clause.ambiguous = true ∧ (s = true → h = true)

private theorem report_iff (f : File) (s h b a : Bool) (sig act : Prop) (d : Findings)
    (hb : b = true ↔ sig) (ha : b = true ∧ a = true ↔ act) :
    d = judge (mode s) f.c f.clause h b a ↔ Report f s h sig act d := by
  have spec : Report f s h sig act (judge (mode s) f.c f.clause h b a) := by
    refine ⟨Negotiations.trap_iff .., hb, ?_, ?_⟩
    · rw [after_iff, Negotiations.trap_iff, ha, and_assoc]
    · rw [Interest.against, hb]
      rfl
  refine ⟨fun eq => eq.symm ▸ spec, fun p => ?_⟩
  have ht := Bool.eq_iff_iff.mpr (p.trap.trans spec.trap.symm)
  have hs := Bool.eq_iff_iff.mpr (p.signature.trans spec.signature.symm)
  have hi := Bool.eq_iff_iff.mpr (p.invoke.trans spec.invoke.symm)
  have hw := Bool.eq_iff_iff.mpr (p.against.trans spec.against.symm)
  cases d
  simp only at ht hs hi hw
  rw [ht, hs, hi, hw]

theorem effective_iff {f : File} {a : Bool} (p : Allowed f a) :
    contract f = true ∧ a = true ↔ Realized f ∧ a = true := by
  rcases p with ⟨w, _⟩ | ⟨_, rfl⟩
  · simp [Interest.contract_iff, w.1, w]
  · simp



theorem facts_iff (f : File) (s h : Bool) (d : Findings) (r : Bool) (v : Outcome) :
    Together f s h d r v ↔
      Admissible f ∧ f.clause.intention.allows h = true ∧ Allowed f v.gain ∧
      (r = true ↔ Realized f) ∧ Report f s h (Signed f) (Cited f) d ∧
      Report f s h (Entered f) (Realized f ∧ v.gain = true) v.accepted ∧
      (v.reproach = true ↔ Realized f ∧ v.gain = true ∧ f.clause.ambiguous = true ∧
        (s = true → h = true)) := by
  have hc : signed f = true ∧ cited f = true ↔ Cited f := by
    rw [signed_iff, cited_iff]
    exact ⟨And.right, fun w => ⟨cited_signed w, w⟩⟩
  obtain ⟨a, e, k⟩ := v
  rw [together_iff]
  simp only [outcome, Outcome.mk.injEq, true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro pa
  have hk : Interest.application f s h a = true ↔ Realized f ∧ a = true ∧
      f.clause.ambiguous = true ∧ (s = true → h = true) := by
    have act := effective_iff pa
    rw [show (Realized f ∧ a = true ∧ f.clause.ambiguous = true ∧ (s = true → h = true)) ↔
        (Realized f ∧ a = true) ∧ f.clause.ambiguous = true ∧ (s = true → h = true)
        from and_assoc.symm, ← act]
    cases s <;> simp [Interest.application, and_assoc, and_left_comm, and_comm]
  rw [and_left_comm (a := d = _), Bool.eq_iff_iff (a := r), realized_iff, draftOf,
    report_iff _ _ _ _ _ _ _ _ (signed_iff f) hc,
    report_iff _ _ _ _ _ _ _ _ (Interest.contract_iff f) (effective_iff pa),
    Bool.eq_iff_iff (a := k), hk]

private theorem difference {x y : Bool} {P Q : Prop}
    (left : x = true ↔ P) (right : y = true ↔ Q) (sub : Q → P) :
    x ≠ y ↔ P ∧ ¬ Q := by
  have le := fun h => left.mpr (sub (right.mp h))
  rw [← left, ← right]
  cases x <;> cases y <;> simp_all

variable {f : File} {s h : Bool} {d : Findings} {r : Bool} {v : Outcome}

theorem same_trap (t : Together f s h d r v) : d.trap = v.accepted.trap := by
  obtain ⟨_, _, _, _, l, e, _⟩ := (facts_iff ..).mp t
  exact Bool.eq_iff_iff.mpr (l.trap.trans e.trap.symm)

theorem signature_gap (t : Together f s h d r v) :
    d.signature ≠ v.accepted.signature ↔ Signed f ∧ ¬ Entered f := by
  obtain ⟨_, _, _, _, l, e, _⟩ := (facts_iff ..).mp t
  exact difference l.signature e.signature entered_signed


theorem invoke_gap (t : Together f s h d r v) :
    d.invoke ≠ v.accepted.invoke ↔
      f.clause.ambiguous = true ∧ h = true ∧ Cited f ∧ ¬ (Realized f ∧ v.gain = true) := by
  obtain ⟨_, _, _, _, l, e, _⟩ := (facts_iff ..).mp t
  rw [difference l.invoke e.invoke
    (fun p => ⟨p.1, p.2.1, realized_cited p.2.2.1⟩)]
  constructor
  · rintro ⟨⟨x, y, z⟩, no⟩
    exact ⟨x, y, z, fun a => no ⟨x, y, a⟩⟩
  · rintro ⟨x, y, z, no⟩
    exact ⟨⟨x, y, z⟩, fun a => no a.2.2⟩

theorem findings_gap (t : Together f s h d r v) :
    d ≠ v.accepted ↔
      (Signed f ∧ ¬ Entered f) ∨
      (f.clause.ambiguous = true ∧ h = true ∧ Cited f ∧ ¬ (Realized f ∧ v.gain = true)) := by
  rw [← signature_gap t, ← invoke_gap t]
  constructor
  · intro ne
    by_cases hs : d.signature = v.accepted.signature
    · by_cases hi : d.invoke = v.accepted.invoke
      · obtain ⟨_, _, _, _, l, e, _⟩ := (facts_iff ..).mp t
        have eq : Signed f ↔ Entered f := by rw [← l.signature, ← e.signature, hs]
        have hw : d.against = v.accepted.against := by
          rw [Bool.eq_iff_iff, l.against, e.against, eq]
        have ht := same_trap t
        exfalso
        apply ne
        cases d
        simp only at ht hs hi hw
        rw [ht, hs, hi, hw]
      · exact Or.inr hi
    · exact Or.inl hs
  · rintro (bad | bad) eq
    · exact bad (congrArg Findings.signature eq)
    · exact bad (congrArg Findings.invoke eq)



theorem broader_gap (t : Together f s h d r v) :
    v.reproach ≠ v.accepted.invoke ↔
      s = false ∧ h = false ∧ f.clause.ambiguous = true ∧ Realized f ∧ v.gain = true := by
  obtain ⟨_, _, _, _, _, e, k⟩ := (facts_iff ..).mp t
  rw [difference k e.invoke (fun p => ⟨p.2.2.1, p.2.2.2, p.1, fun _ => p.2.1⟩)]
  cases s <;> cases h <;> simp [and_comm, and_assoc, and_left_comm]
  all_goals exact fun a b c => ⟨a, b, c⟩



theorem possible_iff (f : File) (s : Bool) (e : Findings) :
    Interest.Possible f s e ↔ ∃ h d r v, Together f s h d r v ∧ v.accepted = e := by
  rw [Interest.several]
  constructor
  · rintro ⟨ok, h, a, ph, pa, rfl⟩
    exact ⟨h, draftOf f s h, realized f, outcome f s h a,
      (together_iff ..).mpr ⟨ok, ph, (advantage_iff ..).mp pa, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨h, d, r, v, t, rfl⟩
    obtain ⟨ok, ph, pa, _, _, eq⟩ := (together_iff ..).mp t
    exact ⟨ok, h, v.gain, ph, (advantage_iff ..).mpr pa,
      congrArg Outcome.accepted eq.symm⟩



theorem extension_iff (f : File) (s : Bool) (d : Findings) :
    (∃ h r v, Together f s h d r v) ↔
      (∃ xs, decideText (mode s) f.c f.cut (Interest.seen f) f.offer f.clause (acts f) =
        some xs ∧ d ∈ xs) ∧ advantage f ≠ .conflict := by
  have existsGain : (∃ a, Allowed f a) ↔ advantage f ≠ .conflict := by
    simp only [← advantage_iff]
    cases advantage f <;> decide
  rw [← draft_projection, ← existsGain]
  cases ok : Interest.usable f with
  | false => simp [together_iff, evaluate, ← Interest.usable_iff, ok]
  | true =>
    simp only [evaluate, ok, if_true, Option.map, Option.some.injEq, together_iff,
      ← Interest.usable_iff, true_and]
    constructor
    · rintro ⟨h, _, v, ph, pa, eq, _, _⟩
      exact ⟨⟨_, rfl, List.mem_map.mpr ⟨row f s h, List.mem_map.mpr
        ⟨h, (Evidence.option_iff ..).mpr ph, rfl⟩, eq.symm⟩⟩, v.gain, pa⟩
    · rintro ⟨⟨_, rfl, mem⟩, a, pa⟩
      obtain ⟨_, m, rfl⟩ := List.mem_map.mp mem
      obtain ⟨h, ph, rfl⟩ := List.mem_map.mp m
      exact ⟨h, realized f, outcome f s h a, (Evidence.option_iff ..).mp ph, pa, rfl, rfl, rfl⟩

end Dogma.Faith.Negotiations.SignatureUse
