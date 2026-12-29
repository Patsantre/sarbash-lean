import Dogma.JoinedStory
import Dogma.OffsetRegister
set_option autoImplicit false
namespace Dogma.Offset.Triangle



theorem replaceBound (h : Hearing.File) (u t cut : Moment)
    (delivery : h.d.notice.what.received=some t)
    (upperBound : h.bornPassive.through t=true)
    (prior : u.through h.bornPassive=true) :
    Hearing.verdict {} {h with bornPassive:=u} cut=Hearing.verdict {} h cut := by
  have past : u.through t=true := by
    simp only [Moment.through_iff] at upperBound prior ⊢
    omega
  have eq : Hearing.threshold {} {h with bornPassive:=u} cut=Hearing.threshold {} h cut := by
    funext v
    have point (g : Hearing.File) : Hearing.point {} g t=t := rfl
    have equal (x : Moment) : Hearing.adjusted {} {h with bornPassive:=x}=Hearing.adjusted {} h := rfl
    simp only [Hearing.threshold,delivery,Option.any,point,upperBound,past,equal]
  simp only [Hearing.verdict,eq]

theorem registry (f : File) (s : Cession.Share) (n : Item Statement) (t u : Moment)
    (r : Register.Registry) (record : Register.Recorded r (original f s n).d.passive u)
    (posted : Links f s n) (arrival : n.what.received=some t) (ordered : n.time.through t=true)
    (wire : ∀ e, f.price.wire=some e → u.through e.time=true)
    (prior : u.through f.price.event.move.date=true)
    (same : s.acquired.terms=f.price.initial.terms) (consistent : fitsDate f=true) :
    Hearing.verdict {} {(original f s n) with bornPassive:=u} t=
      Hearing.verdict {} (original f s n) t := by
  have before := posted.2.2.2.2.2.2.2.2.2
  have knownTo := (known f.price).2.1
  have mat := record.2.2 s.acquired.terms.due rfl
  rw [same] at mat
  let h := {(original f s n) with bornPassive:=knownBy f.price}
  have bound : h.bornPassive.through t=true := by
    change (knownBy f.price).through t=true
    simp only [Moment.through_iff] at before knownTo ordered ⊢
    omega
  have r₁ := replaceBound h u t t arrival bound ((upper ..).mpr ⟨mat,prior,wire⟩)
  have r₂ := replaceBound h (byThen f) t t arrival bound consistent
  exact r₁.trans r₂.symm

namespace Tests
open Joined Joined.Story
def source := original (story.contest free) story.residual story.letter
def actual : Register.Registry :=
  ⟨fun k => if k=11 then some source.d.passive else none,
    fun k => if k=11 then some (step 0) else none,fun _ => none,fun _ => none⟩

theorem twoDates :
    source.bornPassive=step 1 ∧ (story.bilateral free story.letter).bornPassive=step 1 ∧
    story.sale.date=step 2 ∧ Register.recorded actual source.d.passive (step 0)=true ∧
    Register.recorded actual source.d.passive (step 2)=false ∧
    Hearing.verdict {} {source with bornPassive:=step 0} (step 9)=.yes ∧
    Hearing.verdict {} source (step 9)=.yes := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Offset.Triangle
