import Dogma.VendingTimeRange
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Timing.Vending.Visit.Duty.Boundary



def consult (a : Terms) (f : File) (t : Moment) : Option (Award × Option Observation) :=
  (require a f t).map fun d => (d, if ready f t 1 then some (assess f t) else none)

theorem outside (a f t) :
    consult a f t = none ↔ ¬ (Ordinary a f ∧ Paid f t) := by
  simp [consult,require,ordinary_iff,paid_iff]

theorem ordered (a f t d y) :
    consult a f t = some (d,y) ↔ require a f t = some d ∧
      (if ready f t 1 then some (assess f t) else none) = y := by
  cases e : require a f t <;> simp [consult,e]

theorem limited (a f t d) :
    consult a f t = some (d,none) ↔
      Ordinary a f ∧ Paid f t ∧ d.sale = f.sale ∧
      d.term = .fewMinutesAfter f.payment.uid f.payment.time ∧ ¬ Record f t := by
  rw [ordered,duty_iff]
  simp [ready_iff,and_assoc]

theorem seen_iff (a f t d z) :
    consult a f t = some (d,some z) ↔
      Ordinary a f ∧ Record f t ∧ d.sale = f.sale ∧
      d.term = .fewMinutesAfter f.payment.uid f.payment.time ∧
      (z.issued=true ↔ Issued f t) ∧ Supports f t z.delay := by
  rw [ordered,duty_iff]
  by_cases r : Record f t
  · have g : ready f t 1 = true := (ready_iff ..).mpr ⟨r,by decide⟩
    simp [g,r,known f t r,verdict r,and_assoc]
  · simp [ready_iff,r]

theorem apart {a f t d z} (h : consult a f t = some (d,some z))
    (few : Nat → Prop) (inhabited : ∃ k, few k) (outer : ∀ k, few k → Range k) :
    (∃ k, few k ∧ ∃ x, under a f t k = some x) ∧
    ∀ k, few k → ∀ x, under a f t k = some x →
      (x.delivered=true ↔ z.issued=true) ∧
      (z.delay=.late → x.missed=true) ∧ (z.delay=.clear → x.missed=false) := by
  obtain ⟨s,r,_,_,given,stable⟩ := (seen_iff ..).mp h
  constructor
  · obtain ⟨k,hk⟩ := inhabited
    have p := (outer k hk).1
    exact ⟨k,hk,finding f t k,(under_iff ..).mpr ⟨s,r,p,bounds r k p⟩⟩
  · intro k hk x e
    obtain ⟨_,_,_,i,j⟩ := (under_iff ..).mp e
    refine ⟨i.trans given.symm,?_,?_⟩
    · intro u
      rw [u] at stable
      exact j.mpr (stable k (outer k hk))
    · intro u
      rw [u] at stable
      have n : x.missed ≠ true := fun yes => stable k (outer k hk) (j.mp yes)
      exact Bool.eq_false_iff.mpr n

theorem lateAtThirty {a f t} (s : Ordinary a f) (r : Record f t)
    (h : f.payment.time.day + 30 ≤ t.day) (n : ¬Issued f t) :
    consult a f t = some (⟨f.sale,.fewMinutesAfter f.payment.uid f.payment.time⟩,
      some ⟨false,.late⟩) := by
  refine (seen_iff ..).mpr ⟨s,r,rfl,rfl,by simp [n], (high ..).mpr ?_⟩
  exact ⟨by omega,fun e p u v => (n ⟨e,p,u,v⟩).elim⟩

end Dogma.Timing.Vending.Visit.Duty.Boundary
