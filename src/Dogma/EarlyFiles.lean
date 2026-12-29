import Dogma.EarlyDirection
set_option autoImplicit false
namespace Dogma.Destination.Early

theorem applicable (v p es m f) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) :
    Compatible v p es m f ↔ Possible m f.heard := by
  refine ⟨And.left, fun h => ⟨h, fun valid => ?_⟩⟩
  obtain ⟨_,_,_,_,⟨e,a,s⟩,_⟩ := valid
  exact (clear_iff ..).mpr (.inl ⟨e,a,s.symm,Nat.le_trans (pool.2.2.2 e a).2.2.1 late⟩)

theorem available (v p es m fs) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) (b : Bool) :
    (assess v p es m fs).allows b=true ↔
      ∃ k, Possible m k ∧ chosen v p es m k=b ∧ ∃ f ∈ fs, f.heard=k := by
  rw [possible]
  constructor
  · rintro ⟨f,q,h,w⟩
    exact ⟨f.heard,h.1,(existing v p es m f pool late).symm.trans w,f,q,rfl⟩
  rintro ⟨k,h,w,f,q,rfl⟩
  exact ⟨f,q,(applicable _ _ _ _ _ pool late).mpr h,(existing v p es m f pool late).trans w⟩

theorem sameStatus (v p es m fs) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) (cover : Covers m fs) :
    assess v p es m fs=implied v p es m := by
  have criterion (b : Bool) :
      (assess v p es m fs).allows b=true ↔ (implied v p es m).allows b=true := by
    rw [available _ _ _ _ _ pool late,implied,Evidence.conclude_iff]
    simp only [completions_iff]
    exact ⟨fun ⟨k,h,q,_⟩ => ⟨k,h,q⟩,fun ⟨k,h,q⟩ => ⟨k,h,q,cover k h⟩⟩
  have ext (a b : Evidence) : (∀ y, a.allows y=true ↔ b.allows y=true) → a=b := by
    cases a <;> cases b <;> decide
  exact ext _ _ criterion

theorem fullSelection (r p es m d fs) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) (cover : Covers m fs)
    (ctx : r.isolatedTie=false) :
    first r p es m d fs=select r p es (.only m) d := by
  simp [first,select,priority,assignment,ctx,(covers_iff ..).mpr cover,sameStatus _ _ _ _ _ pool late cover]

theorem fullPosting (r p es m d fs) (pool : Pool p es)
    (late : p.whenPaid.day≤m.sent.day) (cover : Covers m fs)
    (ctx : r.isolatedTie=false) :
    run r d es.length p es (first r p es m d fs)=report r p es (.only m) d := by
  rw [fullSelection _ _ _ _ _ _ pool late cover ctx]
  rfl

namespace Trials
def unobserved := {note 8 with heard:=.unknown}
def silent := {known with heard:={known.heard with heard:=false}}
def sideBySide :=
  let r : Rule := {view:=explanation,isolatedTie:=true}
  let p := paid 100
  (amounts (report r p together (named 8) usual),
   amounts (run r usual together.length p together (first r p together (note 8) usual [known])))

theorem omitted :
    let gap := (0,0,0,100,some Problem.missingDirection)
    observe unobserved=gap ∧ applied [known] unobserved=gap ∧
    applied [silent] unobserved=gap ∧ applied [known,silent] unobserved=gap ∧
    sideBySide=((50,50,0,0,none),toB) := by
  intro gap; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Destination.Early
