import Dogma.EconomicForecast
set_option autoImplicit false
namespace Dogma.Injury.Restitution

theorem bound (v x plans n) : estimate v x plans n=.yes ↔
    (∃ s, s ∈ plans) ∧
    ∀ s ∈ plans, ∃ a, evaluate v x s=some a ∧ 0<n ∧ n≤a.openAmount := by
  have ok (s) : ((evaluate v x s).any fun r => decide (0<n ∧ n≤r.openAmount))=true ↔
      ∃ a, evaluate v x s=some a ∧ 0<n ∧ n≤a.openAmount := by
    cases evaluate v x s <;> simp [Option.any]
  constructor
  · intro e
    have p := (opportunity _ _ _ _ e).2
    rw [estimate] at e
    split at e
    · contradiction
    rw [p] at e
    simp only [beq_iff_eq] at e
    split at e
    · contradiction
    split at e
    · simpa only [Evidence.certain_iff,ok] using e
    · contradiction
  · rintro ⟨⟨s,k⟩,u⟩
    have a : plans.isEmpty=false := by cases plans <;> first | contradiction | rfl
    obtain ⟨r,j,_⟩ := u s k
    have y := ((evaluate_iff ..).mp j).1
    simp [sameMatter] at y
    have h : plans.all (fun s => (evaluate v x s).isSome)=true := by
      rw [List.all_eq_true]
      intro b m
      obtain ⟨z,e,_⟩ := u b m
      rw [e];rfl
    simp only [estimate,a,y.1.2,h]
    exact Evidence.certain_iff .. |>.mpr ⟨⟨s,k⟩,fun b m => (ok b).mpr (u b m)⟩

theorem refuseExtra (v x plans n s a) (i : s ∈ plans) (h : evaluate v x s=some a)
    (p : 0<n) : estimate v x plans (a.openAmount+n)≠.yes := by
  intro k
  obtain ⟨u,e,_,r⟩ := ((bound ..).mp k).2 _ i
  rw [h] at e
  cases e
  omega

theorem minimal (v x plans n) (h : estimate v x plans n=.yes) :
    ∀ s ∈ plans, ∃ face b, Accounted v (fixed x face) b ∧
      ∀ m, Value.Repair.Balanced x.asset x.actions (effect x s)
          (volumeOf (fixed x face) b) m → n≤m := by
  intro s i
  obtain ⟨a,k,_,e⟩ := ((bound ..).mp h).2 _ i
  obtain ⟨face,b,q,_,l⟩ := restores v x s a k
  exact ⟨face,b,q,fun m w => Nat.le_trans e (l m w)⟩

theorem unproved (v) (x : Record) (ps n) (h : x.opportunity≠.yes) : estimate v x ps n≠.yes :=
  fun e => h (opportunity _ _ _ _ e).2
end Dogma.Injury.Restitution
