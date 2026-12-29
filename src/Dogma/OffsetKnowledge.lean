import Dogma.PublicOffsetPositions
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000
namespace Dogma.Offset.Public
open Revision

namespace Knowledge
inductive Meaning where
  | papers | dispatched | delivery
  deriving DecidableEq, Repr

def recordedAt (m : Meaning) (u : Packet) (k : Moment) : Bool :=
  match m with
  | .papers => true
  | .dispatched => u.pair.notice.time.through k
  | .delivery => u.pair.notice.what.received.any (fun d => d.through k)

def visible (m : Meaning) (u : Packet) :=
  ((file u).statements u.pair.notice.uid).any (fun s => recordedAt m u (convert s.known))



def inspect (m : Meaning) (v : Reading) (u : Packet) (p : Integrated.Policy) :=
  ((review v u p).1, if visible m u then (review v u p).2 else none)

def Seen (m : Meaning) (u : Packet) :=
  ∃ s, (file u).statements u.pair.notice.uid = some s ∧
    (convert s.known).through (asOf u) = true ∧
    recordedAt m u (convert s.known) = true

theorem checked (m v u p b) :
    (inspect m v u p).2 = some b ↔ (review v u p).2 = some b ∧ Seen m u := by
  have witness : visible m u = true ↔ ∃ s,
      (file u).statements u.pair.notice.uid = some s ∧
      recordedAt m u (convert s.known) = true := by
    unfold visible
    cases (file u).statements u.pair.notice.uid <;> simp [Option.any]
  change (if visible m u then (review v u p).2 else none) = some b ↔ _
  constructor
  · intro h
    split at h
    · next z =>
      obtain ⟨s,hs,ok⟩ := witness.mp z
      obtain ⟨_,⟨_,t,_,ht,_,⟨_,_,_,_,g,_⟩⟩,_⟩ := (public_iff ..).mp h
      rw [hs] at ht
      cases Option.some.inj ht
      exact ⟨h,s,hs,g,ok⟩
    · cases h
  · rintro ⟨ok,s,f,_,g⟩
    exact (if_pos (witness.mpr ⟨s,f,g⟩)).trans ok

theorem proof_iff (m v u p b) :
    (inspect m v u p).2 = some b ↔
      (Strip u ∧ Documents u ∧ Eligible v u.pair (asOf u) ∧
       Consumed (sheet u.pair).start b u.pair.notice.what.amount ∧ b.net = u.posted) ∧
      Seen m u := by rw [checked,public_iff]

theorem papers (v u p) : inspect .papers v u p = review v u p := by
  cases h : (review v u p).2 with
  | none =>
    simp only [review] at h
    simp [inspect,review,h]
  | some b =>
    obtain ⟨_,⟨_,s,_,a,_,⟨_,_,_,_,g,_⟩⟩,_⟩ := (public_iff ..).mp h
    exact Prod.ext rfl (((checked .papers v u p b).mpr ⟨h,s,a,g,rfl⟩).trans h.symm)

theorem receipt {m v u p b} (h : (inspect m v u p).2 = some b) :
    ∃ d, u.pair.notice.what.received = some d ∧ u.pair.notice.time.through d = true ∧
      d.through (asOf u) = true ∧ Clear v u.pair (operative v u.pair d) := by
  obtain ⟨⟨_,_,⟨_,_,_,_,d,a,c,k,g⟩,_⟩,_⟩ := (proof_iff ..).mp h
  refine ⟨d,a,c,?_,g⟩
  cases e : v.early with
  | whenReceived => simpa [operative,e] using k
  | carryForward => exact ((later_iff _ _ _ _ e).mp k).1

theorem chain {v u p b} (h : (inspect .delivery v u p).2 = some b) :
    (inspect .dispatched v u p).2 = some b ∧ (inspect .papers v u p).2 = some b := by
  obtain ⟨b0,s,a,c,k⟩ := (checked ..).mp h
  obtain ⟨d,hd,t,_⟩ := receipt h
  refine ⟨(checked ..).mpr ⟨b0,s,a,c,?_⟩, by rw [papers]; exact b0⟩
  simp only [recordedAt,hd,Option.any] at k
  change u.pair.notice.time.through (convert s.known) = true
  rw [Moment.through_iff] at t k ⊢
  omega
end Knowledge
end Dogma.Offset.Public
