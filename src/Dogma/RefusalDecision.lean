import Dogma.RefusalAlone
set_option autoImplicit false

namespace Dogma.PartnerDeal.OtherAct.Response
open Secondary

theorem preserved {ver v b d q} (p : OtherAct.transfer ver v b d=some q) :
    transfer ver v b d=some q := by
  obtain ⟨x,k,s,r⟩ := (OtherAct.transfer_iff ..).mp p
  exact (transfer_iff ..).mpr ⟨x,((oldCase ..).mp k).1,s,r⟩

theorem newOnly {ver b d x} (k : Bound ver b d x) {v q}
    (h : transfer ver v b d=some q) :
    OtherAct.transfer ver v b d = none ↔ ¬ Dated x := by
  constructor
  · intro blocked date
    have old := (OtherAct.selected ..).mpr ((oldCase ..).mpr ⟨k,date⟩)
    have now := (selected ..).mpr k
    simp only [OtherAct.transfer,old] at blocked
    simp only [transfer,now] at h
    rw [blocked] at h
    contradiction
  · intro absent
    cases p : OtherAct.transfer ver v b d with
    | none => rfl
    | some y =>
      obtain ⟨u,j,_⟩ := (OtherAct.transfer_iff ..).mp p
      obtain ⟨g,f⟩ := (oldCase ..).mp j
      have e : x=u := Option.some.inj (((selected ..).mpr k).symm.trans ((selected ..).mpr g))
      exact False.elim (absent (e.symm ▸ f))

theorem withoutDate {ver v b d x} (k : Bound ver b d x)
    (s : Single v b d x) (nd : ¬Dated x) (q : Bool) :
    transfer ver v b d=some q ↔
      (q=true ↔ Refusal x d ∧ rows b x.a d.time=[]) := by
  have eq : Trigger x d 1 ↔ Refusal x d := by
    constructor
    · rintro (⟨t,h,_⟩|r)
      · exact False.elim (nd ⟨t,h⟩)
      · exact r
    · exact Or.inr
  rw [←eq,transfer_iff]
  constructor
  · rintro ⟨y,j,_,z⟩
    have e : y=x := Option.some.inj (((selected ..).mpr j).symm.trans ((selected ..).mpr k))
    subst y
    exact z
  · exact fun z => ⟨x,k,s,z⟩

theorem alternatives {ver v b d q x} (k : Bound ver b d x)
    (s : Single v b d x) (nd : ¬Dated x) (p : transfer ver v b d=some q) :
    (q=true ∧ Refusal x d ∧ rows b x.a d.time=[]) ∨
    (q=false ∧ rows b x.a d.time ≠ []) := by
  have y := (withoutDate k s nd q).mp p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := k.2.2.2.2
  by_cases e : rows b x.a d.time=[]
  · obtain z|z|z := a
    · exact False.elim (nd z)
    · exact .inl ⟨y.mpr ⟨z,e⟩,z,e⟩
    · exact False.elim (z e)
  · exact .inr ⟨Bool.eq_false_iff.mpr fun f => e (y.mp f).2,e⟩

end Dogma.PartnerDeal.OtherAct.Response
