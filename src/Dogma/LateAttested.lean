import Dogma.LateCausalPurchase


set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Redress.Delay.Priority

theorem confirmed (x a t) : read x a t=.yes ↔
    attested x a=true ∧ option x.plan (Need.title x) a.fromDelay t=true := by
  simp only [controls,attested,Bool.and_eq_true,beq_iff_eq,acquired,Need.title]
  simp only [and_assoc,and_comm,and_left_comm]

def claim (v : Scope) (x : Need.History) (a : Proof) (b : Fault.File) (t : Moment) (l : Loss) :=
  if attested x a then pay v x.plan (Need.title x) a.fromDelay b t l else none

theorem remedy (v x a b t l d) :
    claim v x a b t l=some d ↔
      read x a t=.yes ∧ (v=.autonomous ∨ refused x a t=true) ∧
      b.breach.event=a.fromDelay.atTime ∧ x.plan.debt=b.breach.debt ∧ b.breach.kind=.missing ∧
      Fault.award .business .text b t l=some d := by
  rw [claim,Defects.if_result,owing,confirmed]
  cases h : attested x a <;> simp [refused,h,and_assoc]

theorem depends (x a b t l d) :
    claim .attached x a b t l=some d ↔
    refused x a t=true ∧ claim .autonomous x a b t l=some d := by
  simp [remedy,and_comm,and_left_comm,and_assoc]

theorem grounds (v x a b t l d) (h : claim v x a b t l=some d) :
    Fault.liable (Fault.resolve .business .text b t)=.yes ∧
    Interest b.breach t l ∧ l.id≠x.plan.debt.key ∧ newDuty b.breach l=d := by
  obtain ⟨_,_,_,g,_,m⟩ := (remedy ..).mp h
  rw [g]
  exact (Fault.attach ..).mp m

theorem earlierCause (x a t d k u) (w : x.why=.receipt d k u) (h : read x a t=.yes) :
    a.fromDelay.atTime.earlier u.time=true := by
  obtain ⟨_,_,q,_,_,v,_⟩ := handed x a t d k u w h
  simp only [Moment.through_iff,Moment.before_iff] at q v ⊢
  omega

theorem needed (v x a b t l d r k u) (w : x.why=.receipt r k u)
    (h : claim v x a b t l=some d) :
    Qualifies (Need.replacement r k) u ∧ u.what.units=r.qty ∧
    b.breach.event.earlier u.time=true ∧ u.time.through t=true := by
  obtain ⟨p,_,ca,_⟩ := (remedy ..).mp h
  obtain ⟨_,_,_,m,n,_,s,q⟩ := handed x a t r k u w p
  refine ⟨m,n,ca.symm ▸ earlierCause x a t r k u w p,?_⟩
  simp only [Moment.through_iff] at s q ⊢
  omega
end Dogma.Redress.Delay.Priority
