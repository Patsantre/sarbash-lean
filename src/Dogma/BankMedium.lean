import Dogma.GuaranteeRelay



set_option autoImplicit false

namespace Dogma.Guarantee.BankMedium
open Revision Revision.Relay Certificate

def issued (x : File) := Relay.original x.d x.mode


def lastCopy (x : File) : Paper :=
  match x.onward with
  | none => x.copy
  | some u => u.copy



def content (p : Paper) : Paper :=
  {p with text := {p.text with writing :=
    {p.text.writing with authenticatedIssuer := none, reliableTerms := true}}}

def Preserved (x : File) : Prop :=
  content x.copy = content (issued x) ∧ content (lastCopy x) = content (issued x)

def unchanged (x : File) :=
  content x.copy == content (issued x) && content (lastCopy x) == content (issued x)

theorem unchanged_iff (x) : unchanged x = true ↔ Preserved x := by
  simp [unchanged, Preserved]


def FinalStep (x : File) (t : Moment) : Revision.Delivery → Prop
  | .directly =>
    x.d.step.recipient = x.d.text.parties.named ∧ x.onward = none ∧
    (Review.point x.d.step.atTime).earlier t = true
  | .viaPrincipal =>
    x.d.step.recipient = x.d.text.parties.principal ∧
    ∃ u, x.onward = some u ∧ u.author = x.d.text.parties.principal ∧
      u.recipient = x.d.text.parties.named ∧ u.copy = x.copy ∧
      (Review.point x.d.step.atTime).earlier u.atTime = true ∧ u.atTime.earlier t = true

def Journey (x : File) (t : Moment) (v : Revision.Delivery) : Prop :=
  three x.d.text.parties = true ∧ Intake.Left x.d t ∧ x.d.step.action = .handedOver ∧
  FinalStep x t v

theorem lastStep_iff (x : File) (t : Moment) (v : Revision.Delivery)
    (distinct : three x.d.text.parties = true) :
    legs x t = true ∧ path x = v ↔ FinalStep x t v := by
  have ne : x.d.text.parties.principal ≠ x.d.text.parties.named := by
    simp only [three, Bool.and_eq_true, bne_iff_ne] at distinct
    exact distinct.1.1
  by_cases hp : x.d.step.recipient = x.d.text.parties.principal
  · cases v <;> cases h : x.onward <;>
      simp [legs, path, FinalStep, hp, ne, h, and_assoc]
  · cases v <;> cases h : x.onward <;>
      simp [legs, path, FinalStep, hp, h, and_assoc]

theorem Journey.sameCopy {x t v} (h : Journey x t v) : lastCopy x = x.copy := by
  have f := h.2.2.2
  cases v with
  | directly => simp [lastCopy, f.2.1]
  | viaPrincipal =>
    obtain ⟨_, u, he, _, _, hc, _⟩ := f
    simp [lastCopy, he, hc]



def signedRoute (x : File) (t : Moment) : Option Revision.Delivery :=
  if x.mode == .paper && x.signature == some x.d.text.parties.guarantor &&
     unchanged x && three x.d.text.parties && Intake.left x.d t &&
     x.d.step.action == .handedOver && legs x t then some (path x)
  else none

def Signed (x : File) (t : Moment) (v : Revision.Delivery) : Prop :=
  x.mode = .paper ∧ x.signature = some x.d.text.parties.guarantor ∧
  Preserved x ∧ Journey x t v

private theorem selected (b : Bool) (u v : Revision.Delivery) :
    (if b then some u else none) = some v ↔ b = true ∧ u = v := by
  cases b <;> simp

theorem signed_iff (x t v) : signedRoute x t = some v ↔ Signed x t v := by
  simp only [signedRoute, selected, Bool.and_eq_true, beq_iff_eq, unchanged_iff, Intake.left_iff,
    Signed, Journey, and_assoc]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right
    (fun hd => and_congr_right' (and_congr_right' (lastStep_iff x t v hd))))))



def examination (x : File) :=
  examine (lastCopy x) x.d.text.parties.guarantor x.certify x.inventory

def Attested (x : File) :=
  Verified (lastCopy x) x.d.text.parties.guarantor x.certify x.inventory

theorem examination_iff (x) : examination x = .accepted ↔ Attested x :=
  verified_iff ..

private theorem recover (x : File) (h : Verified x.copy x.d.text.parties.guarantor
    x.certify x.inventory) (same : content x.copy = content (issued x)) :
    x.copy = issued x := by
  let restore := fun p : Paper => {p with text := {p.text with writing :=
    {p.text.writing with authenticatedIssuer := some x.d.text.parties.guarantor, reliableTerms := true}}}
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2.2.1
  have eq : restore (content x.copy) = x.copy := by
    simp only [restore, content, ← h₁, ← h₂]
  rw [← eq, same]
  rfl



theorem delivered_route_iff (x t v) :
    delivered x t = true ∧ path x = v ↔
    Journey x t v ∧ Preserved x ∧
    (x.mode ≠ .paper ∨ x.signature = some x.d.text.parties.guarantor) ∧ Attested x := by
  rw [Relay.delivered_iff]
  constructor
  · rintro ⟨⟨hd, hl, ha, he, hs, hv, hu⟩, hp⟩
    have j : Journey x t v := ⟨hd, hl, ha, (lastStep_iff x t v hd).mp ⟨hu, hp⟩⟩
    refine ⟨j, ?_, hs, ?_⟩
    · rw [Preserved, j.sameCopy, he]
      exact ⟨rfl, rfl⟩
    · rwa [Attested, j.sameCopy]
  · rintro ⟨j, hc, hs, hv⟩
    rw [Attested, j.sameCopy] at hv
    obtain ⟨hu, hp⟩ := (lastStep_iff x t v j.1).mpr j.2.2.2
    exact ⟨⟨j.1, j.2.1, j.2.2.1, recover x hv hc.1, hs, hv, hu⟩, hp⟩

theorem delivered_paper_iff (x t v) :
    x.mode = .paper ∧ delivered x t = true ∧ path x = v ↔
      signedRoute x t = some v ∧ examination x = .accepted := by
  rw [delivered_route_iff, signed_iff, examination_iff]
  constructor
  · rintro ⟨hm, hj, hc, hs, hv⟩
    exact ⟨⟨hm, hs.resolve_left (fun hn => hn hm), hc, hj⟩, hv⟩
  · rintro ⟨⟨hm, hs, hc, hj⟩, hv⟩
    exact ⟨hm, hj, hc, .inr hs, hv⟩

end Dogma.Guarantee.BankMedium
