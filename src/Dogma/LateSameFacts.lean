import Dogma.LateOnset
set_option autoImplicit false
set_option maxHeartbeats 4900000
namespace Dogma.Redress.Delay.Priority

theorem redated (c p u v t r)
    (a : covers c p u=true) (b : covers c p v=true) (e : Moment.through u v=true) :
    reject .exclusion c p v t r=true ↔
      v.through r.received=true ∧ reject .exclusion c p u t r=true := by
  have q : fullDelay .exclusion c p u=true := a
  have w : fullDelay .exclusion c p v=true := b
  cases l : v.through r.received with
  | false => simp [reject,l]
  | true =>
    have z : u.through r.received=true := by
      simp only [Moment.through_iff] at e l ⊢
      omega
    simp [reject,l,z,w,q]

theorem sameRefusal (x t) : Need.refuses x t=true ↔
    refused x (fromFacts x) t=true ∧ during x (Need.whenLost x.why)=true := by
  have f : Need.refuses x t=true ↔ Need.option x t=true ∧ ∃ r, x.letter=some r ∧
      reject .exclusion x.plan (Need.title x).portion (Need.whenLost x.why) t r=true := by
    simp [Need.refuses,Need.option,used_iff,Need.title,and_assoc]
  rw [f,action]
  have swap (h : Need.option x t=true) (r : Release.Refusal) :
      reject .exclusion x.plan (Need.title x).portion (Need.whenLost x.why) t r=true ↔
        (Need.whenLost x.why).through r.received=true ∧
        reject .exclusion x.plan (Need.title x).portion (fromFacts x).fromDelay.atTime t r=true := by
    have b := ((sameOption ..).mp h).2
    have w := (Bool.and_eq_true ..).mp h |>.1
    exact redated _ _ _ _ _ _ (((witnesses ..).mp ⟨w,b⟩).2.1) b (eventOrder x w)
  constructor
  · rintro ⟨a,r,i,m⟩
    obtain ⟨p,l⟩ := (sameOption ..).mp a
    exact ⟨⟨p,r,i,(swap a r).mp m⟩,l⟩
  rintro ⟨⟨p,r,i,m⟩,l⟩
  have h := (sameOption ..).mpr ⟨p,l⟩
  exact ⟨h,r,i,(swap h r).mpr m⟩

theorem sameRemaining (x t) : Need.remains x t=true ↔
    openRight x (fromFacts x) t=true ∧ during x (Need.whenLost x.why)=true := by
  have l : Need.remains x t=true ↔ Need.option x t=true ∧
      allLive x.plan (Need.title x).portion t=true ∧ ¬Need.refuses x t=true := by
    cases e : Need.evidence x <;> simp [Need.remains,canStill,Need.option,Need.refuses,e,and_assoc]
  have r : openRight x (fromFacts x) t=true ↔ read x (fromFacts x) t=.yes ∧
      allLive x.plan (Need.title x).portion t=true ∧ ¬refused x (fromFacts x) t=true := by
    rw [confirmed]
    cases e : attested x (fromFacts x) <;> simp [openRight,available,refused,e,and_assoc]
  rw [l,r,sameOption,sameRefusal]
  by_cases h : during x (Need.whenLost x.why)=true <;> simp [h]

end Dogma.Redress.Delay.Priority
