import Dogma.Defects
set_option autoImplicit false
namespace Dogma.Defects
open Actor



def report (v : Reading) (c : Case) (complete : Bool) :=
  if complete && c.frame.intact && c.frame.remote && !c.frame.assigned && c.frame.same then
    some (both v c)
  else none

theorem initiative_iff (v c complete y) :
    report v c complete = some y ↔ complete = true ∧ c.frame.intact = true ∧
    Outsider c.frame ∧ ¬ Commissioned c.frame ∧ Same c.frame ∧ both v c = y := by
  simp [report,←remote_iff,←assigned_iff,same_iff,and_assoc]

theorem own_act_only (v : Reading) (c : Case) (y)
    (h : report v c true = some y) :
    (∀ p, y.1 = some p ↔ Bad c ∧ p = c.frame.proposal.what.giver) ∧
    y.1 ≠ some c.frame.principal.debtor ∧
    y.2 = delay c := by
  obtain ⟨_,whole,third,alone,_,rfl⟩ := (initiative_iff ..).mp h
  have u (p : Person) :
      quality v c = some p ↔ Bad c ∧ p = c.frame.proposal.what.giver := by
    simp [quality_iff,Responsible,whole,third,alone]
  exact ⟨u,fun eq => third.1 ((u _).mp eq).2.symm,rfl⟩

theorem no_quality_of_money (c : Case) (k) (v)
    (h : c.frame.principal.object = .money k) :
    quality v c = none ∧ ∀ z, loss c z = false := by
  simp [quality,loss,harmKind,h,Foreign.money]

theorem separate_cases :
    report .literal supply true = some (some 30,some 10) ∧
    report .literal supply false = none ∧
    report .context supply true = some (some 30,some 10) ∧
    report .context {supply with delivered:=false} true = some (none,some 10) ∧
    report .context (incident (.money 1) false false true 10 true) true =
      some (none,some 10) ∧
    report .context (incident (.thing 6) true false true 10 true) true = none := by decide
end Dogma.Defects
