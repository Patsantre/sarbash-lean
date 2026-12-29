import Dogma.PersonalInstruction



set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction
open Actor PersonalOffer

def tender (f : File) : Tender :=
  { frame := f.frame, due := f.due, excuseDelay := f.excuseDelay,
    selectPerson := select f f.offered, threats := f.threats }


def Ready (f : File) : Prop :=
  f.debt.debtor ≠ f.debt.creditor ∧ f.frame.intact = true ∧ Outsider f.frame ∧
  Same f.frame ∧ f.frame.proposal.what.units = f.debt.units

def Basis (f : File) : Prop :=
  Commissioned f.frame ∨
  ((∃ k, f.debt.object = .money k) ∧ f.due.earlier f.offered = true ∧ f.excuseDelay = false) ∨
  ∃ h ∈ f.threats, Danger f.frame h

theorem basis_iff (f) : (∃ a, Cause .listed (tender f) a) ↔ Basis f := by
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | order => exact .inl h
    | overdue => exact .inr (.inl h.2)
    | loss => exact .inr (.inr h.2)
    | management => cases h.2.1
  · intro h
    by_cases p : Commissioned f.frame
    · exact ⟨.order, p⟩
    rcases h with bad | late | risk
    · contradiction
    · exact ⟨.overdue, p, late⟩
    · exact ⟨.loss, p, risk⟩

theorem fullScope (f) :
    inFull (tender f) = true ∧ Established .listed (tender f) ↔
    Ready f ∧ (Basis f ∨ Personal f f.offered) := by
  have full : inFull (tender f) = true ↔ f.frame.proposal.what.units = f.debt.units :=
    beq_iff_eq _ _
  have sel : (∃ s, s ∈ (tender f).selectPerson) ↔ Personal f f.offered := personal_iff ..
  rw [full, Established, basis_iff, sel]
  constructor
  · rintro ⟨u, a, i, o, s, _, _, b⟩
    exact ⟨⟨a, i, o, s, u⟩, b⟩
  · rintro ⟨⟨a, i, o, s, u⟩, b⟩
    exact ⟨u, a, i, o, s, rfl, .inl u, b⟩

theorem scopeAt (f) (r : Ready f) :
    Established .listed (tender f) ↔ Basis f ∨ Personal f f.offered := by
  have u : inFull (tender f) = true := (beq_iff_eq _ _).mpr r.2.2.2.2
  simpa only [u, r, true_and] using fullScope f


theorem must_iff (f) (r : Ready f) :
    must .listed (tender f) = true ↔ Basis f ∧ ¬ Personal f f.offered := by
  have clear : (tender f).selectPerson = [] ↔ ¬ Personal f f.offered := clear_iff ..
  constructor
  · intro h
    obtain ⟨ok, b⟩ := (required_iff ..).mp h
    exact ⟨(basis_iff f).mp b, clear.mp ok.2.2.2.1⟩
  · rintro ⟨b, n⟩
    exact (only _ _ ((scopeAt f r).mpr (.inl b))).mpr (clear.mpr n)

theorem choices (f) (r : Ready f) :
    (Choice.decline ∈ options .listed (tender f) ↔ Personal f f.offered) ∧
    (Choice.accept ∈ options .listed (tender f) ↔ Basis f ∨ Personal f f.offered) := by
  rw [decline, accept, scopeAt f r]
  have p : (∃ s, s ∈ (tender f).selectPerson) ↔ Personal f f.offered := personal_iff ..
  exact ⟨⟨fun h => p.mp h.2, fun h => ⟨.inr h, p.mpr h⟩⟩, Iff.rfl⟩



theorem replacement (f) (r : Ready f) (m : Mandate f) :
    must .listed (tender f) = true ↔
      Entrusted f f.offered ∧ ∀ c ∈ f.clauses, ¬ Named f c := by
  rw [must_iff f r, mandateDuty f _ m]
  constructor
  · rintro ⟨_, h⟩
    simp [not_or] at h
    exact ⟨h.2, h.1⟩
  · rintro ⟨e, free⟩
    exact ⟨.inl (actualOrder e), fun h =>
      h.elim (fun ⟨c, hc, n⟩ => free c hc n) (fun a => a e)⟩

theorem twoRisks (f) (r : Ready f) (o : Commissioned f.frame)
    (p : Personal f f.offered) :
    f.debt.debtor ≠ f.third ∧ exposed .listed (tender f) = [f.debt.debtor, f.third] ∧
    must .listed (tender f) = false ∧ Choice.accept ∈ options .listed (tender f) ∧
    Choice.decline ∈ options .listed (tender f) := by
  obtain ⟨s, hs⟩ := (personal_iff ..).mpr p
  exact both _ _ ((scopeAt f r).mpr (.inr p)) o s hs



def read (f : File) : Option Result :=
  if inFull (tender f) then judge .listed (tender f) f.cut f.replies else none

def Observed (f : File) : Option Choice → Prop
  | none => given (tender f) f.cut f.replies = []
  | some a => ∃ x, given (tender f) f.cut f.replies = [x] ∧ x.what.act = a

def Effect (f : File) (c : Option Choice) (z : Result) : Prop :=
  match c with
  | none => z = ⟨none, none, some f.debt.answer⟩
  | some .accept => z = ⟨some .accept, some true, none⟩
  | some .decline =>
    (Personal f f.offered ∧ z = ⟨some .decline, some true, some f.debt.answer⟩) ∨
    (¬ Personal f f.offered ∧ z = ⟨some .decline, some false, some f.debt.answer⟩)

theorem observed_iff (f c) :
    single (given (tender f) f.cut f.replies) = some c ↔ Observed f c := by
  cases c <;> simp only [Observed]
  all_goals
    cases given (tender f) f.cut f.replies with
    | nil => simp [single]
    | cons x xs => cases xs <;> simp [single]

theorem effect_iff (f c z) (r : Ready f) (b : Basis f ∨ Personal f f.offered) :
    result .listed (tender f) c = z ↔ Effect f c z := by
  have n : 0 < f.debt.units := Nat.lt_of_lt_of_le r.2.2.2.1.1.2.2.2 r.2.2.2.1.2
  have stays : Verification.stillOwed f.debt (residual (tender f) false) =
      some f.debt.answer := by
    simp [tender, Verification.stillOwed, residual, taken, settle, File.debt,
      Nat.ne_of_gt n, Bond.answer]
  have gone : Verification.stillOwed f.debt (residual (tender f) true) = none := by
    simp [Verification.stillOwed, residual, taken, settle, tender,
      (remote_iff ..).mpr r.2.2.1, (same_iff ..).mpr r.2.2.2.1, r.2.2.2.2, File.debt]
  have pr := choices f r
  cases c with
  | none =>
    change Result.mk none none (Verification.stillOwed f.debt (residual (tender f) false)) = z ↔ _
    rw [stays]
    exact eq_comm
  | some a =>
    cases a with
    | accept =>
      have yes := pr.2.mpr b
      change Result.mk _ (some (decide (Choice.accept ∈ options .listed (tender f))))
        (Verification.stillOwed f.debt (residual (tender f) true)) = z ↔ _
      simp [yes, gone, Effect, eq_comm]
    | decline =>
      change Result.mk _ (some (decide (Choice.decline ∈ options .listed (tender f))))
        (Verification.stillOwed f.debt (residual (tender f) false)) = z ↔ _
      by_cases p : Personal f f.offered
      · simp [pr.1.mpr p, stays, Effect, p, eq_comm]
      · simp [mt pr.1.mp p, stays, Effect, p, eq_comm]



theorem read_iff (f z) :
    read f = some z ↔
    Ready f ∧ (Basis f ∨ Personal f f.offered) ∧
    available (tender f) f.cut f.replies = true ∧
    ∃ c, Observed f c ∧ Effect f c z := by
  have gate : read f = some z ↔ inFull (tender f) = true ∧
      judge .listed (tender f) f.cut f.replies = some z := by
    cases e : inFull (tender f) <;> simp [read, e]
  rw [gate, record, ← and_assoc, fullScope]
  constructor
  · rintro ⟨⟨r, b⟩, a, c, s, u⟩
    exact ⟨r, b, a, c, (observed_iff ..).mp s, (effect_iff _ _ _ r b).mp u⟩
  · rintro ⟨r, b, a, c, s, u⟩
    exact ⟨⟨r, b⟩, a, c, (observed_iff ..).mpr s, (effect_iff _ _ _ r b).mpr u⟩

theorem joint (f z) (h : read f = some z) :
    (must .listed (tender f) = true ↔ ¬ Personal f f.offered) ∧
    (Choice.decline ∈ options .listed (tender f) ↔ Personal f f.offered) ∧
    Choice.accept ∈ options .listed (tender f) ∧
    Observed f z.seen ∧ Effect f z.seen z := by
  obtain ⟨r, b, _, c, seen, e⟩ := (read_iff ..).mp h
  have same : z.seen = c := by
    cases c with
    | none => rw [show z = _ from e]
    | some a =>
      cases a with
      | accept => rw [show z = _ from e]
      | decline => rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [same]
  exact ⟨(only _ _ ((scopeAt f r).mpr b)).trans (clear_iff ..),
    (choices f r).1, (choices f r).2.mpr b, seen, e⟩

theorem trustUnchanged (f : File) (e : Evidence) :
    tender {f with trust := e} = tender f ∧ read {f with trust := e} = read f := ⟨rfl, rfl⟩

end Dogma.Foreign.PersonalInstruction
