import Dogma.LinkedAssessment
import Dogma.BatchCases
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity

theorem extent (f e v u r w n) : canAct f e v u r w n=true ↔
    choose r v u (snapshot f e.act.time) w n=true ∧
    ∃ k, Received f.x.principal e.act.time (accepted f e) k ∧ k+n≤f.x.principal.units := by
  rw [canAct,Bool.and_eq_true]
  by_cases g : choose r v u (snapshot f e.act.time) w n=true
  · have p := ((may_iff ..).mp ((choose_iff ..).mp g).1).2.1
    simp [g,remains,← received_iff]
    omega
  · simp [g]

theorem remaining (f e sites a v u r w n h z) (j : assess f e sites a v u r w n h=some z) :
    z.available=true ↔ choose r v u (snapshot f e.act.time) w n=true ∧
      ∃ k, Received f.x.principal e.act.time (accepted f e) k ∧ k+n≤f.x.principal.units := by
  rw [← (oneView .. |>.mp j).2.2.2.1,extent]

theorem complete (f e sites a v u r w n h z) (j : assess f e sites a v u r w n h=some z)
    (q : f.x.principal.units≤volume f.x.principal e.act.time (accepted f e)) :
    z.available=false := by
  rw [← Bool.not_eq_true,remaining _ _ _ _ _ _ _ _ _ _ _ j]
  rintro ⟨m,k,s,d⟩
  have p := ((may_iff ..).mp ((choose_iff ..).mp m).1).2.1
  rw [←received_iff] at s
  omega

theorem acceptedNow (f e sites a v u r w n h z) (j : assess f e sites a v u r w n h=some z)
    (m : e.received=true) (i : Qualifies f.x.principal e.act)
    (k : e.act.what.units=f.x.principal.units) :
    z.available=false ∧
    (Quality.count ⟨f.x.principal,e.act.time,sites⟩ e e.act.time).openAmount=0 := by
  have g := (direct_iff ..).mpr i
  constructor
  · apply complete _ _ _ _ _ _ _ _ _ _ _ j
    simp only [accepted,m,if_true]
    generalize tape f e.act.time=xs
    induction xs with
    | nil => simp [volume,Moment.through,g,k]
    | cons y ys ih =>
      rw [List.cons_append,volume]
      omega
  · simp [Quality.count,m,balance,settle,volume,Moment.through,g,k]

open Exchange.Batch

theorem both (f e sites a v u r w n h z) (o : Order) (p : Nat)
    (j : assess f e sites a v u r w n h=some z)
    (lot : o.lot=f.x.principal) (price : o.cash=f.x.advance.claim)
    (s : sue .accepted o {} (accepted f e) e.act.time {} (priceClaim o p) none=some .pass) :
    ∃ k m, Received f.x.principal e.act.time (accepted f e) k ∧
      Received f.x.advance.claim e.act.time (accepted f e) m ∧
      m+p≤k*o.unitPrice ∧ (z.available=true → k+n≤f.x.principal.units) := by
  obtain ⟨_,_,d,⟨_,x,y⟩,_,_,_,_,_,_,_,_,_,ff⟩ := (sue_iff ..).mp s
  have g := (author_rule o (accepted f e) d e.act.time {} p).1.mp ff
  rw [lot] at x
  rw [price] at y
  refine ⟨_,_,x,y,g,?_⟩
  intro q
  obtain ⟨_,k,paid,lim⟩ := (remaining _ _ _ _ _ _ _ _ _ _ _ j).mp q
  rw [←received_iff] at x paid
  rwa [←x,paid]

end Dogma.ExchangeTime.Linked.Quantity
