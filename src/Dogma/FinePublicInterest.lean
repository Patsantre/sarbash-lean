import Dogma.PurposeOfFine
set_option autoImplicit false

namespace Dogma.Forfeit.Law.File.Source.Purpose
open Obligations.Penalty (Selected)




structure Link where
  article : Key
  edition : Statute
  aim : Key
  deriving DecidableEq

def verify (book : List Link) (x : Page) (p : Provision) (r : Reason) :=
  if (⟨p.number,p.rule,r.interest⟩ : Link) ∈ book then explained x p r else none

def Supported (book : List Link) (x : Page) (p : Provision) (r : Reason)
    (v : Selected) (k : Key) : Prop :=
  x.papers.law=some p.rule ∧ p.number=r.citation ∧ p.rule=r.wording ∧
    r.publicAim=.yes ∧ Due x .law v ∧ k=r.interest ∧ ⟨p.number,p.rule,k⟩ ∈ book

theorem evidence (book x p r v k) :
    verify book x p r = some (v,k) ↔ Supported book x p r v k := by
  unfold verify Supported
  split <;> rename_i h
  · rw [motive]
    exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f,by rw [f];exact h⟩,
           fun ⟨a,b,c,d,e,f,_⟩ => ⟨a,b,c,d,e,f⟩⟩
  · refine ⟨(fun t => nomatch t), ?_⟩
    rintro ⟨_,_,_,_,_,e,a⟩
    rw [e] at a
    exact False.elim (h a)

theorem independent (x p r v k) :
    (∃ book, verify book x p r=some (v,k)) ↔ explained x p r=some (v,k) := by
  constructor
  · rintro ⟨book,t⟩
    unfold verify at t
    split at t
    · exact t
    · contradiction
  · intro t
    exact ⟨[⟨p.number,p.rule,r.interest⟩], by simp [verify,t]⟩

theorem optional (x p r v k) (t : explained x p r=some (v,k)) :
    issue x .law=some v ∧ verify [] x p r=none ∧
      verify [⟨p.number,p.rule,k⟩] x p r=some (v,k) := by
  have m := (motive ..).mp t
  refine ⟨(canClaim ..).mpr m.2.2.2.2.1,by simp [verify],?_⟩
  simp [verify,m.2.2.2.2.2,t]

theorem noRelabel (x p r v k) (l : Link) :
    verify [l] x p r=some (v,k) →
    p.number=l.article ∧ p.rule=l.edition ∧ r.citation=l.article ∧
      r.wording=l.edition ∧ k=l.aim := by
  rw [evidence]
  rintro ⟨_,a,b,_,_,_,w⟩
  have e : (⟨p.number,p.rule,k⟩ : Link)=l := by simpa using w
  subst l
  exact ⟨rfl,rfl,a.symm,b.symm,rfl⟩

theorem sameBook {xs ys : List Link} (h : ∀ l, l ∈ xs ↔ l ∈ ys)
    (x p r) : verify xs x p r=verify ys x p r := by
  unfold verify
  simp only [h]

theorem regardlessOfDraft (book x p r o) :
    verify book (vary x o) p r=verify book x p r := by rfl
end Dogma.Forfeit.Law.File.Source.Purpose
