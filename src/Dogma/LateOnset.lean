import Dogma.LateAttested



set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Delay.Priority

def onset : Need.Why → Moment
  | .date _ e => e.ended
  | .agreement d | .receipt d _ _ => d.agreed

def fromFacts (x : Need.History) := atPoint x (onset x.why)

theorem liveOn (c p t) (v : covers c p t=true) : allLive c p t=true := by
  obtain ⟨a,b,h⟩ := (atLoss ..).mp v
  simp only [allLive,Part.fits,List.all_eq_true,part,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨a,b⟩,?_⟩
  intro i m
  have k := h i m.1 m.2
  simp only [lateDebt,late,Bool.and_eq_true] at k
  exact k.1.1

theorem purchaseDate (x d) : Need.purchase x d=
    (shopping x d d.agreed && covers x.plan ⟨0,x.plan.debt.units⟩ d.agreed) := by
  cases h : covers x.plan ⟨0,x.plan.debt.units⟩ d.agreed
  · simp [Need.purchase,shopping,h]
  simp [Need.purchase,shopping,h,liveOn _ _ _ h,Moment.through]

theorem eventOrder (x : Need.History) (h : Need.evidence x=true) :
    (onset x.why).through (Need.whenLost x.why)=true := by
  cases w : x.why with
  | date | agreement => simp [onset,Need.whenLost,Moment.through]
  | receipt d k u =>
    simp only [Need.evidence,w,Bool.and_eq_true] at h
    have a := h.1.1.2
    simp only [onset,Need.whenLost,Moment.through_iff,Moment.before_iff] at a ⊢
    omega

def during (x : Need.History) (t : Moment) := covers x.plan (Need.title x).portion t
theorem witnesses (x) :
    Need.evidence x=true ∧ during x (Need.whenLost x.why)=true ↔
    attested x (fromFacts x)=true ∧ during x (onset x.why)=true ∧
    during x (Need.whenLost x.why)=true := by
  cases w : x.why <;>
    simp [Need.evidence,attested,fromFacts,atPoint,proof,w,onset,Need.whenLost,during,Need.title,
      purchaseDate,and_assoc,and_left_comm,and_comm]

theorem sameOption (x t) :
    Need.option x t=true ↔ read x (fromFacts x) t=.yes ∧ during x (Need.whenLost x.why)=true := by
  rw [Need.option,Bool.and_eq_true,confirmed,acquired,optionAt]
  simp only [Need.title,fromFacts,atPoint,Ground,during,Bool.and_eq_true,bne_iff_ne,
    beq_iff_eq,true_and,atLoss]
  have a := witnesses x
  have b := eventOrder x
  have c := liveOn x.plan (Need.title x).portion (Need.whenLost x.why)
  simp only [during,Need.title,fromFacts,atPoint,atLoss,allLive,Part.fits,List.all_eq_true,
    part,Bool.and_eq_true,decide_eq_true_eq] at a c
  constructor
  · rintro ⟨w,⟨⟨⟨⟨u,_⟩,f⟩,g⟩,h⟩,l⟩
    obtain ⟨q,r,_⟩ := a.mp ⟨w,l⟩
    exact ⟨⟨q,h,⟨u,b w,g,r.1,r.2.1,r.2.2,fun n j k => (c l).2 n ⟨j,k⟩⟩,f⟩,l⟩
  rintro ⟨⟨q,h,⟨u,_,g,j,k,z,_⟩,f⟩,l⟩
  exact ⟨(a.mpr ⟨q,⟨j,k,z⟩,l⟩).1,⟨⟨⟨⟨u,True.intro⟩,f⟩,g⟩,h⟩,l⟩

end Dogma.Redress.Delay.Priority
