import Dogma.DocumentLoss
import Dogma.CessionAgentDate



set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Window
open Receiver (confirmed)

def agrees (start cut : Moment) (f : Fault.Finding) :=
  f.atTime.inside start cut=true → f.fact.allows true=true

def Supported (s t : Moment) (b : Bond) (d : Defence) :=
  let cut := Fault.record d.close t
  confirmed s cut d.personal ∧
    ∀ a ∈ d.agents, related b a=true →
      agrees s cut a.notResponsible ∧
      ∃ w ∈ d.agents, related b w=true ∧ w.who=a.who ∧ confirmed s cut w.notResponsible

theorem consistent (s t f) :
    (Fault.visible (Receiver.finding s f) t).allows true=true ↔ agrees s t f := by
  cases a : s.through f.atTime <;> cases v : f.atTime.through t <;>
    simp [Receiver.finding,Fault.visible,agrees,Moment.inside,a,v,Evidence.allows]

theorem cleared (s t b d) : exempt .all b t (Defence.atEvent s d)=.yes ↔ Supported s t b d := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := Cession.Defence.Failure.eachPerson _ s _ d h
    refine ⟨p,fun a m r => ⟨?_,q a m r⟩⟩
    have mem : a.atEvent s ∈ (d.atEvent s).agents := List.mem_map_of_mem (Agent.atEvent s) m
    have yes := ((full ..).mp h).2 _ mem r
    have v := (individual_iff b (Fault.record d.close t) a.who (d.atEvent s).agents true).mp
      (by rw [show individual b (Fault.record d.close t) a.who (d.atEvent s).agents=.yes from yes];rfl)
    exact (consistent ..).mp (v _ mem r rfl)
  · rintro ⟨p,q⟩
    apply (full ..).mpr
    refine ⟨(Receiver.dated ..).mpr p,?_⟩
    intro a mem ra
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp mem
    have pos : (individual b (Fault.record d.close t) z.who (d.atEvent s).agents).allows true=true := by
      apply (individual_iff ..).mpr
      intro u n ok _
      obtain ⟨y,i,rfl⟩ := List.mem_map.mp n
      exact (consistent ..).mpr (q y i ok).1
    obtain ⟨y,i,r,w,j⟩ := (q z k ra).2
    have neg : (individual b (Fault.record d.close t) z.who (d.atEvent s).agents).allows false≠true := by
      intro h
      have e := (individual_iff ..).mp h (y.atEvent s) (List.mem_map_of_mem (Agent.atEvent s) i) r w
      change (Fault.visible (Receiver.finding s y.notResponsible) _).allows false=true at e
      rw [(Receiver.dated ..).mpr j] at e
      cases e
    change individual b (Fault.record d.close t) z.who (d.atEvent s).agents=.yes
    cases h : individual b (Fault.record d.close t) z.who (d.atEvent s).agents <;>
      simp [h,Evidence.allows] at pos neg ⊢

theorem byDeadline (s t b d) : liable .all b t (Defence.atEvent s d)=.no ↔ Supported s t b d := by
  rw [← cleared]
  cases a : exempt .all b t (Defence.atEvent s d) <;>
    cases h : Fault.locked (Defence.atEvent s d).close t <;> simp [liable,a,h]

theorem sameWindow (v c n s t d l) :
    recover v c n s t (Defence.atEvent s d) l=recover v c n s t d l := by
  simp only [recover,Defence.again]
  rfl

theorem documentWindow (f m c x t d) :
    Writing.award f m c x t (Defence.atEvent x.refusal.address.whenAt d)=
      Writing.award f m c x t d := by
  simp only [Writing.award,Defence.again]
  rfl

end Dogma.Redress.Cooperate.Window
