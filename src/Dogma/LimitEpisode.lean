import Dogma.DamagesTests
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Injury.Selection
open Obligations.Penalty (DamagesRule)
open Redress

theorem below (w r p d x y upper) :
    (remaining w r p d (some upper) x y).2 ≤ upper := by
  have h := limit w r p d upper
  simp only [remaining,left,DamagesRule.remaining]
  split <;> omega

theorem controlled (v w t u s es src e l a ps r z upper)
    (h : (r,z)∈settle v w t u s es src e l a ps)
    (law : (capOnly e l).2=some upper) :
    t.suitable=true ∧ e.incident.kind=t.kind ∧ z.2≤upper := by
  obtain ⟨j,_,_,_,fee,cash,_,_,rfl⟩ := (settled ..).mp h
  obtain ⟨_,_,k,g⟩ := incident _ _ _ j
  rw [law]
  exact ⟨g,k,below ..⟩

theorem differentBreach (v w) (t : Event) (u s es src) (e : Cap.Entry) (l a ps)
    (m : t.kind≠e.incident.kind ∨ t.suitable=false) :
    settle v w t u s es src e l a ps=[] := by
  have bad : joins t e a=false := by
    cases h : joins t e a
    · rfl
    obtain ⟨_,_,eq,k⟩ := incident _ _ _ h
    rcases m with j|j
    · exact False.elim (j eq.symm)
    rw [k] at j
    contradiction
  simp [settle,bad]

namespace Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair)
def wrong (k : Breach) := {proveLoss 40 with incident:={ (proveLoss 40).incident with kind:=k}}
def capOn (k : Breach) := some {Cap.Trials.law 5 with area:=.breach 17 k}
def ruled (a b limit : Breach) (w := Order.after) (s := (none : Option Source)) :=
  settle .request w {t with kind:=a} (day 6) (day 6) [other] s (wrong b) (capOn limit) pair []
theorem correctCap :
    ruled .missing .missing .forbidden=[(.offset,(15,25))] ∧
    ruled .missing .forbidden .forbidden=[] ∧ ruled .forbidden .forbidden .forbidden=[] ∧
    ruled .missing .defective .defective=[] ∧ ruled .defective .defective .defective=[(.offset,(15,5))] ∧
    ruled .missing .missing .missing=[(.offset,(15,5))] ∧
    ruled .missing .missing .missing .before=[(.offset,(15,0))] ∧
    ruled .missing .missing .missing .after (some (term .cumulative))=[(.cumulative,(15,5))] ∧
    ruled .missing .missing .missing .after (some (term .alternative))=[(.chooseLoss,(0,5))] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Injury.Selection
