import Dogma.CompetitionFile


set_option autoImplicit false
namespace Dogma.Competition.Attach
open Replacement Cession.Bundle

def entry (i : Inventory) (x : Attributes) :=
  i.entries.find? fun a => some a.term.key == x.security

def presented (v : Priority) (f : Facts) (r : Replacement.Reading) (l : Limits)
    (x : Attributes) (i : Inventory) (s : Satellite) (funds : Nat) :=
  if (audit r f l x i).isSome ∧ entry i x=some s then
    Book.usingSecurity v f r l x s funds
  else []

theorem admissible (v f r l x i s funds b) :
    b ∈ presented v f r l x i s funds ↔
      (∃ p, audit r f l x i=some p) ∧ entry i x=some s ∧
        b∈Book.usingSecurity v f r l x s funds := by
  unfold presented
  cases audit r f l x i <;> by_cases h : entry i x=some s <;> simp [h]

theorem fixed (v f r l x i s funds b) (ok : b∈presented v f r l x i s funds)
    (w g u k t d a) (other : a∈presented w g u k x i t d) :
    s=t ∧ s.amount=t.amount := by
  have e := Option.some.inj (((admissible ..).mp ok).2.1.symm.trans
    ((admissible ..).mp other).2.1)
  exact ⟨e,congrArg Satellite.amount e⟩

private theorem found (xs : List Satellite) (s : Satellite) (p : Satellite → Bool)
    (h : xs.find? p=some s) : s∈xs := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rw [List.find?_cons] at h
    cases y : p a
    · exact List.mem_cons_of_mem _ (ih (by simpa [y] using h))
    · simp [y] at h
      exact List.mem_cons.mpr (Or.inl h.symm)

theorem allocation (v f r l x i s funds b) (ok : b∈presented v f r l x i s funds) :
    s∈i.entries ∧ Book.grounds l s.term=true ∧
    ∃ cap p, s.amount=some cap ∧ audit r f l x i=some p ∧
      Fits v ⟨p.remaining,p.acquired.units⟩ p.terms.security.isSome cap funds b := by
  obtain ⟨⟨p,h⟩,g,z⟩ := (admissible ..).mp ok
  obtain ⟨_,_,_,_,q,n,y,t,u,j⟩ := (Book.assessed ..).mp z
  have e := Option.some.inj ((((readback ..).mp h).2.1).symm.trans u)
  subst y
  exact ⟨found _ s (fun a => some a.term.key == x.security) g,q,n,p,t,h,j⟩
end Dogma.Competition.Attach
