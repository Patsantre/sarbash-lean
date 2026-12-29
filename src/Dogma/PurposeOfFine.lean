import Dogma.ForfeitSource



set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Source.Purpose
open Obligations.Penalty (Selected)
open Writing (Offer)

structure Provision where
  number : Key
  rule : Statute

structure Reason where
  citation : Key
  wording : Statute
  interest : Key
  publicAim : Evidence

def vary (x : Page) (o : Option Offer) :=
  {x with papers:={x.papers with draft:=o}}

def without (x : Page) :=
  {x with papers:={x.papers with law:=none}}

def matchesText (x : Page) (p : Provision) (r : Reason) :=
  x.papers.law==some p.rule && p.number==r.citation && p.rule==r.wording &&
    r.publicAim==Evidence.yes

def explained (x : Page) (p : Provision) (r : Reason) :=
  if matchesText x p r then (issue x .law).map fun v => (v,r.interest)
  else none

theorem choice (x o) : issue (vary x o) .law=issue x .law := by rfl
theorem agreement (x) : issue (without x) .agreement=issue x .agreement := by rfl

theorem absent (x : Page) : issue (without x) .law=none := by
  cases h : issue (without x) .law with
  | none => rfl
  | some v =>
    obtain ⟨g,_,a,_⟩ := (canClaim ..).mp h
    obtain ⟨_,_,_⟩ := (minimum ..).mp a
    contradiction

theorem forced (x : Page) (v : Selected) :
    (∀ o, issue (vary x o) .law=some v ∧ issue (without (vary x o)) .law=none) ↔
    Due x .law v := by
  simp [choice,absent,canClaim]

theorem motive (x p r v k) :
    explained x p r=some (v,k) ↔
      x.papers.law=some p.rule ∧ p.number=r.citation ∧ p.rule=r.wording ∧
      r.publicAim=.yes ∧ Due x .law v ∧ k=r.interest := by
  cases h : issue x .law <;>
    simp [explained,matchesText,←canClaim,h,and_assoc] <;>
    intros <;> exact eq_comm

theorem observedRule (x p r v k) (h : explained x p r=some (v,k)) :
    p.rule.subject=key x ∧
    Kind p.rule.cause x.incident.file.breach.kind x.incident.late ∧
    v=⟨.statute,p.rule.minimum⟩ := by
  obtain ⟨u,_,_,_,⟨g,b,c,_⟩,_⟩ := (motive ..).mp h
  obtain ⟨s,w,q,j,z⟩ := (minimum ..).mp c
  rw [u] at w
  cases w
  exact ⟨q,(within_iff _ _ _ _ b).mp j,z⟩

theorem noPromise (x p r v k) (h : explained x p r=some (v,k)) :
    ∀ o, issue (vary x o) .law=some v ∧ issue (without (vary x o)) .law=none :=
  (forced ..).mpr ((motive ..).mp h).2.2.2.2.1

end Dogma.Forfeit.Law.File.Source.Purpose
