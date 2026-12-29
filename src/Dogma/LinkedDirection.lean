import Dogma.LinkedResidueTests
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity

theorem towardBuyer (f e a) (h : admissibleAt f e a=true) :
    Qualifies f.x.principal e.act ∧ f.x.advance.claim.direct e.act=false := by
  simp only [admissibleAt,Bool.and_eq_true] at h
  have q := (direct_iff ..).mp h.1.1.1.2.1
  have p := ((admissible ..).mp h.1.1.1.1).2.2.1.2.2.1
  refine ⟨q,?_⟩
  rw [←Bool.not_eq_true,direct_iff]
  exact fun v => p (q.2.1.symm.trans v.2.1)

theorem sameMoney (f e a) (h : admissibleAt f e a=true) :
    volume f.x.advance.claim e.act.time (accepted f e)=received (snapshot f e.act.time) := by
  have g := (towardBuyer _ _ _ h).2
  change volume f.x.advance.claim e.act.time (tape f e.act.time ++ (if e.received then [e.act] else [])) =
    volume f.x.advance.claim e.act.time (tape f e.act.time)
  generalize tape f e.act.time=xs
  induction xs with
  | nil => cases j : e.received <;> simp [j,volume,g]
  | cons x xs ih =>
    simp only [List.cons_append,volume]
    exact congrArg (Nat.add _) ih

open Exchange.Batch
theorem coherent (c f e sites a v d w n h z) (k : compareAt c f e sites a v d w n h=some z)
    (o : Order) (y : Totals) (p : o.cash=f.x.advance.claim) (b : o.lot=f.x.principal)
    (r : totals o (accepted f e) e.act.time=some y) :
    y.paid=received (snapshot f e.act.time) ∧
    y.taken=volume f.x.principal e.act.time (accepted f e) ∧
    (z.available=true → 0<n ∧ y.taken+n≤o.lot.units) := by
  obtain ⟨_,lot,price⟩ := (totals_iff ..).mp r
  rw [b,←received_iff] at lot
  rw [p,←received_iff] at price
  rw [b,←lot]
  exact ⟨price.symm.trans (sameMoney _ _ _ ((sameRecord ..).mp k).1),rfl,
    fun g => ⟨(limited _ _ _ _ _ _ _ _ _ _ _ k g).1,(limited _ _ _ _ _ _ _ _ _ _ _ k g).2.1⟩⟩

theorem wrongWay (f : Contract) (e : Quality.Event) (a : Timing.Fixed.Reply) (h : Qualifies f.x.advance.claim e.act) :
    admissibleAt f e a=false := by
  rw [←Bool.not_eq_true]
  intro k
  have y := (towardBuyer _ _ _ k).2
  rw [(direct_iff ..).mpr h] at y
  contradiction
end Dogma.ExchangeTime.Linked.Quantity
