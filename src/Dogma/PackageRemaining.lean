import Dogma.PackageNotice
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio

theorem permittedDebt (c xs t z n) (a : Journal c xs t z) (u : 0<n) :
    (z.paid+n)*scale c ≤ dueFor c z.taken ↔
      n*scale c ≤ (sums c z).unpaidAccepted.numerator := by
  rw [((value_iff a _).mp rfl).2.2.1,Nat.add_mul]
  dsimp only
  have p := Nat.mul_pos u (denominators a).1
  omega

theorem noSecondCut (c xs t z h k n)
    (a : Journal c xs t z) (activeNow : active (details c) z t) (ordinary : c.rules={})
    (actual : Held c xs t h k) (q : n*scale c ≤ (sums c z).unpaidAccepted.numerator) :
    k.numerator ≤ (price c-z.paid-n)*k.denominator := by
  obtain ⟨_,g⟩ := limit _ _ _ _ _ _ a activeNow ordinary actual
  have p := (denominators a).1
  have h' : (sums c z).missingPrice.numerator ≤ (price c-z.paid-n)*scale c := by
    have f := (divide a).1
    rw [Nat.mul_sub_right_distrib]
    unfold balance at f
    omega
  have k' := Nat.le_trans g (Nat.mul_le_mul_right k.denominator h')
  rw [Nat.mul_right_comm (price c-z.paid-n)] at k'
  exact (cancelScale _ _ _ p).mp k'

theorem protectedPrice (c xs t z h k n)
    (a : Journal c xs t z) (activeNow : active (details c) z t) (ordinary : c.rules={})
    (actual : Held c xs t h k) :
    againstHold c xs t n h=some .pass ↔
      0<n ∧ n*scale c ≤ (sums c z).unpaidAccepted.numerator := by
  have now := actual.2.2.2.2.2.1
  have atCourt : court .accepted c {} xs t {} (priceClaim (details c) n)=some .pass ↔
       0<n ∧ n*scale c ≤ (sums c z).unpaidAccepted.numerator := by
    rw [seller _ _ _ _ _ a activeNow.1,activeNow.2.1,eq_self_iff_true,true_and]
    exact ⟨fun ⟨p,q⟩ => ⟨p,(permittedDebt _ _ _ _ _ a p).mp q⟩,
      fun ⟨p,q⟩ => ⟨p,(permittedDebt _ _ _ _ _ a p).mpr q⟩⟩
  simp only [againstHold,bind,Option.bind,(held_iff _ _ _ _ _ now).mpr actual,(read_iff ..).mpr a]
  cases eq : court .accepted c {} xs t {} (priceClaim (details c) n) with
  | none => simp [←atCourt,eq]
  | some ans =>
    change (if ans=Answer.pass ∧ (price c-z.paid-n)*k.denominator<k.numerator then some Answer.suspension else some ans)=some .pass ↔ _
    constructor
    · intro d
      split at d
      · cases d
      · exact atCourt.mp (eq.trans d)
    · intro w
      have x := noSecondCut _ _ _ _ _ _ _ a activeNow ordinary actual w.2
      have e := Option.some.inj (eq.symm.trans (atCourt.mpr w))
      rw [if_neg (fun y => Nat.not_lt_of_ge x y.2),e]

end Dogma.Exchange.Batch.Package
