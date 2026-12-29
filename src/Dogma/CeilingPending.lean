import Dogma.CeilingChoice
set_option autoImplicit false
namespace Dogma.Redress.Fault.Intent
open Guarantee.Ceiling (Blame)

theorem awaiting (g d c) (h : establish g d c false=some .unsettled) :
    g=none ∧ d=.unknown ∧ c=false := by
  cases g with
  | none => cases d <;> cases c <;> simp [establish,attitude,Evidence.meet] at h ⊢
  | some y => cases y <;> cases d <;> cases c <;> simp [establish,attitude,Evidence.meet] at h

theorem openRecord (a d t) (h : assess a d t false=some .unsettled) :
    merged a d t=a ∧ degree a (record a.close t)=none ∧ locked a.close t=false := by
  obtain ⟨g,u,l⟩ := awaiting _ _ _ (Agreement.admitted _ _ _ _ _ h).1
  have no : visible d (record a.close t)≠.yes := by
    intro yes
    unfold indications at u
    rw [yes] at u
    cases k : care a.review (record a.close t) <;> simp [k,Evidence.meet] at u
  exact ⟨by simp [merged,no],g,l⟩

theorem notReady (u v a t) (g : degree a (record a.close t)=none)
    (l : locked a.close t=false) : liable (resolve u v a t)≠.yes := by
  intro positive
  obtain ⟨reg,kind,_,yes,seen⟩ := positiveRecord _ _ _ _ positive
  have w : visible a.wrongful (record a.close t)=.yes := by simp [visible,yes,seen]
  simp only [resolve,reg.1,reg.2.1,reg.2.2,g,l,w,show (a.breach.kind==Breach.none)=false by simp [kind]] at positive
  have zero (s d b) : liable (responsibility s d none b false)≠.yes := by
    cases s <;> cases d <;> cases b <;> decide
  simp at positive
  split at positive
  · contradiction
  · exact zero _ _ _ positive
end Dogma.Redress.Fault.Intent

namespace Dogma.Redress.Cap.Intent
theorem noPremature (x r v risk i n) :
    result x r .unsettled i n ∉ views x r v risk := by
  intro found
  obtain ⟨_,h,_,p⟩ := (views_iff ..).mp found
  obtain ⟨w,g,c⟩ := Fault.Intent.openRecord _ _ _ h
  have a := (amount _ _ _ _ _ p).2.2.1
  unfold live at a
  rw [w] at a
  exact Fault.Intent.notReady _ _ _ _ g c a
end Dogma.Redress.Cap.Intent
