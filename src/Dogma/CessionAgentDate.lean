import Dogma.CessionOwnCost
set_option autoImplicit false
namespace Dogma.Cession.Defence.Failure
open Redress Redress.Cooperate

private theorem witness (b t p xs) (h : individual b t p xs=.yes) :
    ∃ w ∈ xs, related b w=true ∧ w.who=p ∧ Fault.visible w.notResponsible t=.yes := by
  induction xs with
  | nil => simp [individual] at h
  | cons a xs ih =>
    rw [individual] at h
    by_cases k : related b a=true ∧ a.who=p
    · simp only [k.1,k.2,beq_self_eq_true,Bool.and_self,if_true] at h
      by_cases e : Fault.visible a.notResponsible t=.yes
      · exact ⟨a,by simp,k.1,k.2,e⟩
      have right : individual b t p xs=.yes := by
        cases u : Fault.visible a.notResponsible t <;>
          cases w : individual b t p xs <;> simp [u,w,Evidence.meet] at h e ⊢
      obtain ⟨w,m,j⟩ := ih right
      exact ⟨w,List.mem_cons_of_mem _ m,j⟩
    · simp [k] at h
      obtain ⟨w,m,j⟩ := ih h
      exact ⟨w,List.mem_cons_of_mem _ m,j⟩

theorem eachPerson (b s t d) (h : exempt .all b t (evidenceFor s d)=.yes) :
    Receiver.confirmed s (Fault.record d.close t) d.personal ∧
    ∀ z ∈ d.agents, related b z=true →
      ∃ w ∈ d.agents, related b w=true ∧ w.who=z.who ∧
        Receiver.confirmed s (Fault.record d.close t) w.notResponsible := by
  obtain ⟨a,q⟩ := (full ..).mp h
  refine ⟨(Receiver.dated ..).mp a,?_⟩
  intro z j d0
  let dated := fun u : Agent => {u with notResponsible:=Receiver.finding s u.notResponsible}
  have mem : dated z ∈ (evidenceFor s d).agents := List.mem_map_of_mem dated j
  obtain ⟨w,m,k,u,e⟩ := witness _ _ _ _ (q _ mem d0)
  change w ∈ d.agents.map dated at m
  obtain ⟨y,i,rfl⟩ := List.mem_map.mp m
  exact ⟨y,i,k,u,(Receiver.dated ..).mp e⟩
end Dogma.Cession.Defence.Failure
