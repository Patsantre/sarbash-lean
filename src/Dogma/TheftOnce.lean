import Dogma.TheftReceipt
set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft
open Redress.Delay
theorem joint (r u x z) (h : hear r u x=some z) :
    x.failure.breach.event=x.calendar.due ∧
    (z.risk=true ↔ start x=true ∧ span x.calendar x.theft=true ∧
       paused x.calendar 0 x.theft.when=false ∧
       (u=.late ∨ statusAt x.failure x.atCut=.yes)) ∧
    (∀ b, z.forDelay=some b ↔ start x=true ∧
      Edge.calculate x.calendar ⟨0,1⟩ x.failure x.atCut x.price=some b) ∧
    (z.forTheft.isSome=true → z.risk=true) ∧ z.total≤x.price.damage.units ∧
    ((z.forDelay.isSome=true ∨ z.forTheft.isSome=true) → z.total=x.price.damage.units) := by
  obtain ⟨m,_,_,_,v,d,w,p⟩ := (invoice ..).mp h
  have same := ((intake ..).mp m).2.2.2.1
  refine ⟨same,by rw [v];exact switch ..,?_,?_,?_,?_⟩
  · intro b
    rw [d,lateClaim,Defects.if_result]
  · rw [w,v]
    cases a : exposed x u <;> simp [accidentClaim,a,Redress.consequence]
  · rw [p];exact (counted ..).1
  · intro ok
    rw [p];simp [overlapCost,ok]

theorem oneBond (r u x z d b) (h : hear r u x=some z)
    (m : z.forDelay=some d) (p : z.forTheft=some b) :
    d=b ∧ z.total=d.units ∧ d.debtor=x.calendar.debt.debtor ∧
      d.creditor=x.calendar.debt.creditor := by
  obtain ⟨a,_,_,_,_,_,k,_⟩ := (invoice ..).mp h
  obtain ⟨g,j,_,_,_,_,_,_,q,_⟩ := (intake ..).mp a
  obtain ⟨_,_,f,_,_,amount⟩ := joint _ _ _ _ h
  have n := amount (Or.inl (by simp [m]))
  obtain ⟨_,_,_,_,rfl⟩ := (Edge.claim ..).mp (((f _).mp m).2)
  rw [k,accidentClaim] at p
  obtain ⟨_,_,_,rfl⟩ := (Redress.cause ..).mp p
  have y := q.1
  simp [n,Redress.newDuty,Redress.Delay.incident,casualty,y,g,← j]

theorem beforeOrAt (r u x z) (h : hear r u x=some z)
    (early : x.theft.when.through x.calendar.due=true) :
    z.delay=none ∧ z.risk=false ∧ z.fate=.ended ∧ z.forDelay=none ∧
      z.forTheft=none ∧ z.total=0 := by
  have no : x.calendar.due.earlier x.theft.when=false := by
    rw [←Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at early;omega
  have a : start x=false := by simp [start,earlier,Edge.first,no]
  have b : exposed x u=false := by
    rw [←Bool.not_eq_true,exposed,switch]
    exact fun j => Bool.noConfusion (a.symm.trans j.1)
  obtain ⟨_,w,d,_,v,k,p,l⟩ := (invoice ..).mp h
  simp [l,v,d,k,w,p,a,b,settleLoss,Risk.creditor,lateClaim,accidentClaim,
    Redress.consequence,overlapCost]
end Dogma.Impediment.Delay.Theft
