import Dogma.LinkedClocks
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity

def originFor : Basis → CountFrom
  | .explanation => .reasonable
  | .independent => .demand .presentation

theorem original (u x) : datesFor (originFor u) x=dates u x := by
  cases u <;> cases h : x.agreedLast <;> simp [datesFor,dates,originFor,h]

theorem originalDue (u x) : due .independent (substituteDate (originFor u) x)=due u x := by
  apply Bool.eq_iff_iff.mpr
  simp only [expired,← origin_iff,original]
  cases u <;> cases k : x.agreedLast <;> simp [due,dates,k,List.any_eq_true]

theorem originalChoice (u x d v w n) :
    choose d v .independent (substituteDate (originFor u) x) w n=choose d v u x w n := by
  unfold choose may available
  rw [originalDue]
  rfl

theorem originalLoss (u x h) :
    damages .independent (substituteDate (originFor u) x) h=damages u x h := by
  unfold damages delay
  rw [sameDays,original]
  rfl

theorem correspondence (f e sites a v u d w n h) :
    compareAt (originFor u) f e sites a v d w n h=assess f e sites a v u d w n h := by
  simp [compareAt,assess,canAct,originalChoice,originalLoss]

theorem limited (c f e sites a v d w n h z) (g : compareAt c f e sites a v d w n h=some z)
    (yes : z.available=true) :
    n>0 ∧ volume f.x.principal e.act.time (accepted f e)+n≤f.x.principal.units ∧
    (f.x.obvious=true ∨ ∃ k,Origin c (snapshot f e.act.time) k ∧ k<e.act.time.day) := by
  rw [← (sameRecord .. |>.mp g).2.2.2.1,Bool.and_eq_true,decide_eq_true_eq,remains] at yes
  obtain ⟨q,b⟩ := yes
  obtain ⟨⟨_,_,cond⟩,pos,_⟩ := (may_iff ..).mp ((choose_iff ..).mp q).1
  refine ⟨pos,by omega,?_⟩
  rcases cond with k|k
  · exact .inr ((expired ..).mp ((due_iff ..).mpr k))
  · exact .inl k
end Dogma.ExchangeTime.Linked.Quantity
