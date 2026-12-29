import Dogma.VenueHistory



set_option autoImplicit false
namespace Dogma.Venue.History

structure View where
  since : Moment
  versions : List Case
  deriving Repr, DecidableEq

structure Frame where
  facts : List Case
  debtor : Option View := none
  creditor : Option View := none
  deriving Repr, DecidableEq

inductive Finding where
  | missing
  | incompatible
  | unsettled
  | knows (site : Nat)
  deriving Repr, DecidableEq

variable (r : Reading) (b : Bond) (born now : Moment) (facts : List Case)

def Fits (v : View) : Prop :=
  facts ≠ [] ∧ (∀ c ∈ facts, c ∈ v.versions) ∧ Certainty.OneDebt b born v.versions

def fits (v : View) :=
  !facts.isEmpty && facts.all (fun c => decide (c ∈ v.versions)) &&
    Certainty.same b born v.versions

theorem fits_iff (v : View) : fits b born facts v = true ↔ Fits b born facts v := by
  cases facts <;> simp [fits, Fits, List.isEmpty, List.all_eq_true, Certainty.same_iff, and_assoc]



def assess : Option View → Finding
  | none => .missing
  | some v =>
    if v.since.through now then
      if fits b born facts v then
        match resolve r b born v.versions with
        | some a => .knows a
        | none => .unsettled
      else .incompatible
    else .missing

def Knows (o : Option View) (a : Nat) : Prop :=
  ∃ v, o = some v ∧ v.since.through now = true ∧
    facts ≠ [] ∧ (∀ c ∈ facts, c ∈ v.versions) ∧ Determines r b born v.versions a

theorem assess_iff (o : Option View) (a : Nat) :
    assess r b born now facts o = .knows a ↔ Knows r b born now facts o a := by
  cases o with
  | none => simp [assess, Knows]
  | some v =>
    simp only [assess]
    constructor
    · intro h
      split at h
      · next time =>
        split at h
        · next ok =>
          obtain ⟨ne,sub,_⟩ := (fits_iff ..).mp ok
          split at h
          · next u k =>
            cases h
            exact ⟨v,rfl,time,ne,sub,(resolve_iff ..).mp k⟩
          · cases h
        · cases h
      · cases h
    · rintro ⟨w,eq,time,ne,sub,det⟩
      cases eq
      have ok := (fits_iff b born facts v).mpr ⟨ne,sub,det.1⟩
      rw [if_pos time, if_pos ok, (resolve_iff ..).mpr det]

theorem missing_iff (o : Option View) :
    assess r b born now facts o = .missing ↔
      ¬ ∃ v, o = some v ∧ v.since.through now = true := by
  cases o with
  | none => simp [assess]
  | some v =>
    cases h : v.since.through now <;> cases j : fits b born facts v <;>
      cases k : resolve r b born v.versions <;> simp [assess, h, j, k]

theorem incompatible_iff (o : Option View) :
    assess r b born now facts o = .incompatible ↔
      ∃ v, o = some v ∧ v.since.through now = true ∧ ¬ Fits b born facts v := by
  cases o with
  | none => simp [assess]
  | some v =>
    cases h : v.since.through now <;> cases j : fits b born facts v <;>
      cases k : resolve r b born v.versions <;> simp [assess, h, ← fits_iff, j, k]

theorem unsettled_iff (o : Option View) :
    assess r b born now facts o = .unsettled ↔
      ∃ v, o = some v ∧ v.since.through now = true ∧ Fits b born facts v ∧
        ¬ ∃ a, Determines r b born v.versions a := by
  cases o with
  | none => simp [assess]
  | some v =>
    cases h : v.since.through now <;> cases j : fits b born facts v <;>
      cases k : resolve r b born v.versions <;> simp [assess, h, ← fits_iff, j, ← resolve_iff, k]

theorem knows_determines (o : Option View) (a : Nat) (h : Knows r b born now facts o a) :
    Determines r b born facts a := by
  obtain ⟨v, _, _, ne, sub, det⟩ := h
  exact restrict r b born v.versions facts ne sub a det

variable (f : Frame)

def both : Option Nat :=
  match assess r b born now f.facts f.debtor, assess r b born now f.facts f.creditor with
  | .knows a, .knows d => if b.debtor != b.creditor && a == d then some a else none
  | _, _ => none

theorem both_iff (a : Nat) : both r b born now f = some a ↔
    b.debtor ≠ b.creditor ∧ Knows r b born now f.facts f.debtor a ∧
      Knows r b born now f.facts f.creditor a := by
  rw [← assess_iff, ← assess_iff]
  unfold both
  cases assess r b born now f.facts f.debtor <;>
    cases assess r b born now f.facts f.creditor <;> simp
  next u d =>
    exact ⟨fun ⟨⟨ne,eq⟩,ua⟩ => ⟨ne,ua,eq.symm.trans ua⟩,
      fun ⟨ne,ua,da⟩ => ⟨⟨ne,ua.trans da.symm⟩,ua⟩⟩

theorem both_determines (a : Nat) (h : both r b born now f = some a) :
    resolve r b born f.facts = some a :=
  (resolve_iff ..).mpr (knows_determines r b born now f.facts f.debtor a
    ((both_iff ..).mp h).2.1)

end Dogma.Venue.History
