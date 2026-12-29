import Dogma.SingleClock
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Guarantee.BankLeaves.Single
open Certificate (Paper)
open Obligations.IndependentGuarantee (Case Terms)
open Obligations.IndependentGuarantee.Commencement

theorem moment {x : Act} {s t d} (h : x.left s t=some d)
    {g : Terms Key Person} (j : Same d g) {c : Act.TimeData} (full : t.day ≤ c.untilDay)
    (early : Witness x s c g) :
    (facts x s c).released g (whenAt t) = .ok (some (.recorded (.exact x.step.atTime))) := by
  obtain ⟨r,n⟩ := record h j full
  obtain ⟨h1,h2,h3⟩ := slots x s c
  have pre : ¬x.step.atTime.day < g.issued := Nat.not_lt_of_ge n
  have self : x.step.atTime.before x.step.atTime=false := by
    simp [Obligations.Surety.Moment.before]
  rw [Case.released,h1]
  simp only [h2,h3]
  erw [r]
  simp only [pre,if_false,ite_false]
  unfold Witness at early
  unfold atStep at early
  rcases early with p|p <;>
    erw [p] <;>
    simp [self,bind,Except.bind,pure,Except.pure,Except.mapError,Option.any]
    <;> rfl

theorem start {x : Act} {s t d} (h : x.left s t=some d)
    {g : Terms Key Person} (j : Same d g) {c : Act.TimeData} (full : t.day ≤ c.untilDay)
    (early : Witness x s c g) (rule : g.validity.start=.dispatch) :
    (facts x s c).opening g (whenAt t) = .ok (some ⟨.recorded (.exact x.step.atTime),
      .exact x.step.atTime⟩) :=
  Obligations.IndependentGuarantee.defaultCommencesAtRelease _ _ _ _ rule (moment h j full early)

end Dogma.Guarantee.BankLeaves.Single
