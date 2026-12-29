import Dogma.PackageCourt
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

theorem oldBasis (o : Order) (h : Priced o) (v : Barrier) (s : Side)
    (xs z t e n) :
    backing v (stated o) s xs z t e n = sufficient v o s xs z t e n := by
  have k : 0<scale (stated o) := h.2.2.1
  apply Bool.eq_iff_iff.mpr
  cases s <;> simp only [backing,back,sufficient,decide_eq_true_eq,oldAmount o _ h,cancelScale _ _ _ k]

theorem oldOutcome (o : Order) (h : Priced o) (v r xs z t e x) :
    outcome v (stated o) r xs z t e x=decideClaim v o r xs z t e x 0 := by
  simp only [outcome,back,decideClaim,eligible,filterClaim,oldBasis _ h,Nat.sub_zero]
  split
  · rfl
  split
  · rfl
  next no =>
    rw [if_neg (fun k => no (Or.inr k))]

theorem oldCourt (o : Order) (v r xs t e x) :
    court v (stated o) r xs t e x=sue v o r xs t e x none := by
  simp only [court,sue,back,oldRead]
  cases g : totals o xs t with
  | none => simp [bind,Option.bind]
  | some z =>
    have p := ((totals_iff ..).mp g).1.1
    simp [bind,Option.bind,reserved,oldOutcome _ p]

theorem sideAmount (c xs t z s n e) (a : Journal c xs t z) :
    eligible .accepted c s {} xs z t e n=true ↔
    match s with
    | .seller => (z.paid+n)*scale c ≤ dueFor c z.taken
    | .buyer => (z.taken+n)*countBy c ≤ bought c z.paid := by
  cases s <;> simp [eligible,exempt_iff,joint_iff,PairedRelief,
    backed_iff _ _ _ _ _ _ _ _ a,Backed,Batch.author]

theorem seller (c xs t z n) (a : Journal c xs t z)
    (d : divisible (details c)=true) :
    court .accepted c {} xs t {} (priceClaim (details c) n)=some .pass ↔
      0<n ∧ mature (details c) z t=true ∧ (z.paid+n)*scale c≤dueFor c z.taken := by
  have cash := (received_iff ..).mpr a.2.2.2.2.2.1
  have clean : EventKeys.Unique (trialKeys xs {} none t) := by
    have a' := Equivalent.addKeys a.2.1 [] .nil (by simp)
    simpa [trialKeys,EventKeys.opt,Option.filter] using a'
  have bound : (z.paid+n)*scale c≤dueFor c z.taken → z.paid+n≤(details c).cash.units :=
    fun h => (cancelScale _ _ _ (denominators a).1).mp (Nat.le_trans h (bounded a).1)
  rw [court_iff]
  simp only [←read_iff,(read_iff ..).mpr a,Option.some.injEq,exists_eq_left,
    coveredClaim,d,Bool.true_or,clean,true_and]
  simp [Allowed,sued,priceClaim,cash,basedOnAcceptance,input,PairedRelief,Backed,Batch.author]
  exact fun _ _ => bound

theorem buyer (c xs t z n) (a : Journal c xs t z)
    (d : divisible (details c)=true) :
    court .accepted c {} xs t {} (goodsClaim (details c) n)=some .pass ↔
      0<n ∧ input (details c) .buyer z t=true ∧ (z.taken+n)*countBy c ≤ bought c z.paid := by
  have goods := (received_iff ..).mpr a.2.2.2.2.1
  have clean : EventKeys.Unique (trialKeys xs {} none t) := by
    have a' := Equivalent.addKeys a.2.1 [] .nil (by simp)
    simpa [trialKeys,EventKeys.opt,Option.filter] using a'
  have bound : (z.taken+n)*countBy c≤bought c z.paid → z.taken+n≤(details c).lot.units :=
    fun h => (cancelScale _ _ _ (denominators a).2).mp (Nat.le_trans h (bounded a).2.2)
  rw [court_iff]
  simp only [←read_iff,(read_iff ..).mpr a,Option.some.injEq,exists_eq_left,
    coveredClaim,d,Bool.true_or,clean,true_and]
  simp [Allowed,sued,goodsClaim,goods,basedOnAcceptance,PairedRelief,Backed,Batch.author]
  exact fun _ _ => bound

end Dogma.Exchange.Batch.Package
