import Dogma.BankMedium




set_option autoImplicit false

namespace Dogma.Guarantee.BankMedium
open Revision Revision.Relay Certificate

inductive Control where
  | origin | integrity
  deriving DecidableEq, Repr



structure Facility where
  network : Key
  issuer : Person
  recipient : Person
  controls : List Control



structure Checks where
  network : Key
  facilities : List Facility
  compared : Option (Paper × Paper)


def available (p : Parties) (a : Checks) :=
  a.facilities.any fun f =>
    f.network == a.network && f.issuer == p.guarantor && f.recipient == p.named &&
    decide (Control.origin ∈ f.controls) && decide (Control.integrity ∈ f.controls)

def CanCheck (p : Parties) (a : Checks) :=
  ∃ f ∈ a.facilities, f.network = a.network ∧ f.issuer = p.guarantor ∧
    f.recipient = p.named ∧ Control.origin ∈ f.controls ∧ Control.integrity ∈ f.controls

theorem available_iff (p a) : available p a = true ↔ CanCheck p a := by
  simp [available, List.any_eq_true, CanCheck, and_assoc]



def origin (x : File) : Evidence :=
  Evidence.ofOption ((lastCopy x).text.writing.authenticatedIssuer.map
    fun p => decide (p = x.d.text.parties.guarantor))

theorem origin_cases (x : File) :
    (origin x = .yes ↔ (lastCopy x).text.writing.authenticatedIssuer =
        some x.d.text.parties.guarantor) ∧
    (origin x = .unknown ↔ (lastCopy x).text.writing.authenticatedIssuer = none) ∧
    (origin x = .no ↔ ∃ p, (lastCopy x).text.writing.authenticatedIssuer = some p ∧
        p ≠ x.d.text.parties.guarantor) := by
  cases h : (lastCopy x).text.writing.authenticatedIssuer with
  | none => simp [origin, h, Evidence.ofOption]
  | some p =>
    by_cases g : p = x.d.text.parties.guarantor <;> simp [origin, h, g, Evidence.ofOption]

inductive TextStatus where
  | changed | unchecked | intact
  deriving DecidableEq, Repr

def Readable (x : File) :=
  x.copy.text.writing.reliableTerms = true ∧ (lastCopy x).text.writing.reliableTerms = true

def Compared (x : File) (a : Checks) :=
  a.compared = some (issued x, lastCopy x)




def textStatus (x : File) (a : Checks) : TextStatus :=
  if x.copy.text.writing.reliableTerms && (lastCopy x).text.writing.reliableTerms then
    if unchanged x then
      if a.compared == some (issued x, lastCopy x) then .intact else .unchecked
    else .changed
  else .unchecked

theorem text_cases (x a) :
    (textStatus x a = .changed ↔ Readable x ∧ ¬ Preserved x) ∧
    (textStatus x a = .unchecked ↔ ¬ Readable x ∨ Preserved x ∧ ¬ Compared x a) ∧
    (textStatus x a = .intact ↔ Readable x ∧ Preserved x ∧ Compared x a) := by
  simp only [textStatus, Bool.and_eq_true, unchanged_iff, beq_iff_eq]
  by_cases hr : Readable x <;> by_cases hp : Preserved x <;> by_cases hc : Compared x a <;>
    simp only [hr, hp, hc] <;>
    unfold Readable at hr <;> unfold Compared at hc <;> simp [hr, hc, unchanged_iff, hp]

inductive Method where
  | signed (via : Revision.Delivery)
  | message (via : Revision.Delivery)
  deriving DecidableEq, Repr




def confirm (x : File) (t : Moment) (a : Checks) : Option Method :=
  if delivered x t then
    match x.mode with
    | .paper => some (.signed (path x))
    | .electronic =>
      if available x.d.text.parties a && textStatus x a == .intact
      then some (.message (path x)) else none
    | .oral => none
  else none



def Confirmed (x : File) (t : Moment) (a : Checks) : Method → Prop
  | .signed v => Signed x t v ∧ Attested x
  | .message v =>
    x.mode = .electronic ∧ Journey x t v ∧ Preserved x ∧
    CanCheck x.d.text.parties a ∧ Attested x ∧ Compared x a

theorem confirm_paper_iff (x t a v) :
    confirm x t a = some (.signed v) ↔
      signedRoute x t = some v ∧ examination x = .accepted := by
  rw [← delivered_paper_iff]
  unfold confirm
  cases x.mode <;> cases delivered x t <;> simp

private theorem wireConditions (x t a v) :
    confirm x t a = some (.message v) ↔
      x.mode = .electronic ∧ (delivered x t = true ∧ path x = v) ∧
      available x.d.text.parties a = true ∧ textStatus x a = .intact := by
  unfold confirm
  cases x.mode <;> cases delivered x t <;> simp
  exact and_comm

theorem confirm_message_iff (x t a v) :
    confirm x t a = some (.message v) ↔
    x.mode = .electronic ∧ Journey x t v ∧ Preserved x ∧
    CanCheck x.d.text.parties a ∧ Attested x ∧ Compared x a := by
  rw [wireConditions, delivered_route_iff, available_iff, (text_cases x a).2.2]
  constructor
  · rintro ⟨hm, ⟨hj, hp, _, hv⟩, ha, _, _, hc⟩
    exact ⟨hm, hj, hp, ha, hv, hc⟩
  · rintro ⟨hm, hj, hp, ha, hv, hc⟩
    have readable : Readable x := by
      have h := hv.2.2.1
      exact ⟨hj.sameCopy ▸ h, h⟩
    exact ⟨hm, ⟨hj, hp, .inl (by simp [hm]), hv⟩, ha, readable, hp, hc⟩

theorem confirm_iff (x t a m) :
    confirm x t a = some m ↔ Confirmed x t a m := by
  cases m with
  | signed v => rw [confirm_paper_iff, signed_iff, examination_iff, Confirmed]
  | message v => exact confirm_message_iff x t a v

theorem none_iff (x t a) : confirm x t a = none ↔ ∀ m, ¬ Confirmed x t a m := by
  simp only [← confirm_iff]
  cases confirm x t a <;> simp

theorem message_checks {x t a v} (h : confirm x t a = some (.message v)) :
    origin x = .yes ∧ examination x = .accepted ∧ textStatus x a = .intact ∧
    available x.d.text.parties a = true := by
  obtain ⟨_, _, _, _, hv, _⟩ := (confirm_message_iff ..).mp h
  have results := ((wireConditions ..).mp h).2.2
  exact ⟨(origin_cases x).1.mpr hv.2.2.2.2.1, (examination_iff x).mpr hv,
    results.2, results.1⟩



theorem method_without_source (x : File) (t : Moment) (a : Checks)
    (consistent : x.inventory ≠ .conflict)
    (wire : (lastCopy x).text.writing.medium = .electronic)
    (clear : (lastCopy x).text.writing.reliableTerms = true)
    (named : (lastCopy x).text.guarantor = some x.d.text.parties.guarantor)
    (missing : (lastCopy x).text.writing.authenticatedIssuer = none)
    (method : ∃ k ∈ x.certify, Fits (lastCopy x) x.d.text.parties.guarantor k) :
    (Certificate.channel (lastCopy x) x.d.text.parties.guarantor x.certify).sameText = true ∧
    examination x = .unconfirmed ∧ confirm x t a = none := by
  have gap : examination x = .unconfirmed := by
    simp [examination, examine, consistent, wire, clear, named, missing]
  refine ⟨?_, gap, ?_⟩
  · simpa only [Certificate.channel, List.any_eq_true, fits_iff] using method
  · rw [none_iff]
    have no : ¬ Attested x := fun h => by
      have accepted := (examination_iff x).mpr h
      rw [gap] at accepted
      cases accepted
    intro m h
    cases m with
    | signed v => exact no h.2
    | message v => exact no h.2.2.2.2.1

theorem change_blocks {x a} (t : Moment) (h : textStatus x a = .changed) :
    signedRoute x t = none ∧ confirm x t a = none := by
  have different := ((text_cases x a).1.mp h).2
  constructor
  · cases he : signedRoute x t with
    | none => rfl
    | some v => exact (different ((signed_iff ..).mp he).2.2.1).elim
  · rw [none_iff]
    intro m hm
    cases m with
    | signed v => exact different hm.1.2.2.1
    | message v => exact different hm.2.2.1

structure Report where
  signedDocument : Option Revision.Delivery
  meansAvailable : Bool
  issuer : Evidence
  text : TextStatus
  certificate : Outcome
  confirmed : Option Method
  deriving DecidableEq, Repr



def review (x : File) (t : Moment) (a : Checks) : Report :=
  ⟨signedRoute x t, available x.d.text.parties a, origin x, textStatus x a,
    examination x, confirm x t a⟩

end Dogma.Guarantee.BankMedium
