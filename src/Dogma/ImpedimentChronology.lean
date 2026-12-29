import Dogma.ImpedimentSurveys

set_option autoImplicit false
namespace Dogma.Impediment.Surveys
def origin (s : Survey) : Origin := ⟨s.duty,s.date,s.loss.routes⟩

theorem blockedAt (s : Survey) (h : examine s=.physicalLoss) :
    blocked s.loss.routes=true := by
  obtain ⟨_,p,n⟩ := (lost ..).mp h
  apply (closed ..).mpr
  refine ⟨?_,p⟩
  rintro ⟨x,r,k⟩
  apply n
  exact ⟨x,r,k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2.1,rfl⟩
theorem still (s : Survey) (h : examine s=.possible ∨ examine s=.temporary) :
    blocked s.loss.routes=false := by
  apply Bool.eq_false_iff.mpr
  intro u
  obtain ⟨n,p⟩ := (closed ..).mp u
  rcases h with h|h
  · exact n ((can ..).mp h)
  simp [examine,p] at h
  (repeat' split at h) <;> contradiction

theorem compatible (r a b t x z) (k : outcome r a b t x=some z) :
    decideAt r (origin a) b.loss t x=some z := by
  cases h : linked a b t
  · simp [outcome,h] at k
  rw [outcome,if_pos h] at k
  simp [linked,Moment.before_iff,Moment.through_iff,and_assoc] at h
  have g : a.date.through t=true := by rw [Moment.through_iff];omega
  have y : later (origin a) b.loss t=blocked b.loss.routes := by
    obtain ⟨i,_,_,_,_,p,q⟩ := h
    have u := (Moment.before_iff ..).mpr p
    have v := (Moment.through_iff ..).mpr q
    simp only [later,origin,Survey.loss,i,beq_self_eq_true,u,v,Bool.true_and]
  rw [decideAt,y]
  cases m : examine a
  · have f := still a (Or.inl m)
    cases j : examine b <;> simp [m,j] at k
    · simp [origin,g,f,still b (Or.inl j),k]
    · simp [origin,g,f,still b (Or.inr j),k]
    · simp [origin,g,f,blockedAt b j,k]
  · simp [m] at k
  · simp [m] at k
  · have f := still a (Or.inr m)
    cases j : examine b <;> simp [m,j] at k
    · simp [origin,g,f,still b (Or.inl j),k]
    · simp [origin,g,f,still b (Or.inr j),k]
    · simp [origin,g,f,blockedAt b j,k]
  · simp [m] at k
    simp [origin,g,blockedAt a m,k]
end Dogma.Impediment.Surveys
