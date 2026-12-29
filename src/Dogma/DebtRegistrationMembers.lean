import Dogma.DebtRegistrationView
set_option autoImplicit false
namespace Dogma.Assumption.Formal.Paperwork
open Obligations.DebtAssumption
open Obligations.ClaimTransfer.Formality

theorem covers (x : Folder) (r : Assumption.Record) (h : Matched x) (a : Aligned x r) (p) :
    (p∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.accepted p) ∧
    (p∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.cut p) := by
  obtain ⟨_,_,_,_,_,part,_,d,_⟩ := h
  obtain ⟨o,w,_⟩ := a
  have m := w.2.2.2.1
  have t (e : Wills.Voted (deal x.draft) r.assents x.accepted p) :
      Wills.Voted (deal x.draft) r.assents x.cut p := by
    obtain ⟨y,i,l,z,k⟩ := e
    refine ⟨y,i,l,?_,k⟩
    simp only [Moment.through_iff] at d z ⊢
    omega
  rw [←part]
  exact ⟨⟨m p,fun i => o p (t i)⟩,fun i => t (m p i),o p⟩

theorem participation (x z v r m i b k y) (h : test x z v r m i b=some (k,y)) :
    ∀ p,(p∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.accepted p) ∧
      (p∈x.evidence.assent ↔ Wills.Voted (deal x.draft) r.assents x.cut p) := by
  obtain ⟨⟨⟨g,_⟩,a,_⟩,_⟩ := (check ..).mp h
  exact covers x r g a

theorem sameRecord (x z v r m i b k y xs)
    (h : test x z v r m i b=some (k,y))
    (mode : x.draft.parties=.creditorAndIncoming)
    (s : r.assents=Takeover.signatures x.draft.text xs) :
    Wills.formed .originalParties (Takeover.pact x.draft.text)
      (Takeover.signatures x.draft.text xs) x.cut=some x.accepted := by
  have a := (check ..).mp h
  have ok := (signatures _ _).mpr a.1.2.1
  have g : deal x.draft=Takeover.pact x.draft.text := by rw [deal,mode];rfl
  simpa [aligned,s,g] using ok
end Dogma.Assumption.Formal.Paperwork
