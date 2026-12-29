import Dogma.RiskBySubject
set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk.Subject
open Mail

theorem paired (x f y z e) : effect x f y = some (z,e) ↔
    inspect x y.time f = some z ∧
    Fiction.onOld x.r x.m x.cause x.permission f.box y = some e := by
  cases i : inspect x y.time f <;>
    cases d : Fiction.onOld x.r x.m x.cause x.permission f.box y <;>
      simp [effect,i,d]

theorem bearing {x f y z e} (h : effect x f y = some (z,e)) :
    e.actualHolder = x.m.next ∧ e.event = y ∧ e.capacity = .previous ∧
    e.credited + e.balance = x.r.b.units ∧ e.credited + e.unapplied = y.what.units ∧
    (e.credited = 0 ↔ z.bearer = none) ∧ (0 < e.credited ↔ z.bearer = some x.m.next) ∧
    (e.balance = 0 ↔ x.r.b.units ≤ y.what.units ∧ z.bearer = some x.m.next) := by
  obtain ⟨i,d⟩ := (paired ..).mp h
  obtain ⟨_,a,b,c,t,u,_⟩ := Fiction.formal d
  have zero := (Fiction.risk d).trans ((prior_iff ..).symm.trans (removed_iff i).symm)
  refine ⟨c,b,a,t,u,zero,?_,?_⟩
  · have seenAll : z.bearer = none ∨ z.bearer = some x.m.next := by
      rcases ((inspect_iff ..).mp i).2.1.2.2 with k|k
      · exact .inr ((risk_iff i _).mpr ⟨rfl,k⟩)
      exact .inl ((removed_iff i).mpr k)
    rcases seenAll with g | g
    · simp [g,zero.mpr g]
    · have pos : 0 < e.credited := Nat.pos_of_ne_zero (fun u => by
        have w := zero.mp u; rw [g] at w; contradiction)
      exact iff_of_true pos g
  · rw [Fiction.extinguished d,risk_iff i]
    exact and_congr_right fun _ => ⟨fun q => ⟨rfl,q⟩,And.right⟩

theorem alternative {x f y z e who d} (h : effect x f y = some (z,e))
    (timely : Timely x.m y.time who d) :
    ∃ z' e', effect x (add f x.m who d) y = some (z',e') ∧ z'.bearer = none ∧
      e'.event = e.event ∧ e'.credited = 0 ∧ e'.balance = x.r.b.units ∧
      e'.balance = e.balance + e.credited := by
  obtain ⟨p,b,t,r,_⟩ := (effect_iff ..).mp h
  obtain ⟨z',w,k⟩ := prevention p timely
  have q := (effect_iff ..).mpr ⟨w,b,t,r,rfl⟩
  obtain ⟨_,a,_,n,_,j,_⟩ := bearing q
  have old := bearing h
  have zero := j.mpr k
  exact ⟨_,_,q,k,a.trans old.2.1.symm,zero,by omega,by omega⟩

end Dogma.Cession.NoticeRisk.Subject
