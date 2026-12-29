import Dogma.CessionRelevant
import Dogma.CessionAnswers
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Cession.Mail.Scope
open Outcomes

theorem transition (b c) (h : Same b c) (k u x) : stage b k u x=stage c k u x := by
  cases x with
  | mk i d t a => cases a <;> simp only [stage,stepEq b c h,dates b c h]

theorem choiceEq (b c) (h : Same b c) (u x) : choices b u x=choices c u x := by
  have g : (fun a => stage b (sample b x.time a) u x)=
      (fun a => stage c (sample c x.time a) u x) := by
    funext a
    rw [transition _ _ h]
    exact equivalent _ _ _ _ _ (samples _ _ h _ _ _)
  rw [choices,choices,g]

theorem walkEq (b c) (h : Same b c) (xs u) : walk b u xs=walk c u xs := by
  have k (s x) : options b s x=options c s x := by
    cases s with
    | none => rfl
    | some a => exact choiceEq _ _ h a x
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [walk,walk,k]
    exact congrArg (List.bind (options c u x)) (funext ih)

theorem unchanged (b c) (h : Same b c) (r t xs) :
    Outcomes.inspect r b t xs=Outcomes.inspect r c t xs := by
  have f : directed b t=directed c t := by
    funext u
    simp only [directed,dates b c h,targetEq b c h]
  simp only [Outcomes.inspect,reviewEq b c h,alternatives,walkEq b c h,f]

theorem outsider (v p q ps l) (a : l.addressed≠l.about.debtor) (r t xs) :
    Outcomes.inspect r ⟨v,p++l::q,ps⟩ t xs=Outcomes.inspect r ⟨v,p++q,ps⟩ t xs :=
  unchanged _ _ (foreign v p q ps l a) _ _ _
end Dogma.Cession.Mail.Scope
