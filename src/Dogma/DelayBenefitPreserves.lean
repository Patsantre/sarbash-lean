import Dogma.DelayBenefitSale


set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits.Delay

theorem unchanged (h w s f n)
    (c : Capital (book h w)) (k : Accrued s f (book h w) n) : Charge h w s f n := by
  have eq : h.debt.principal=(book h w).payment.primary.b := c.2.1
  cases u : s.delay with
  | none =>
    simp only [Accrued,u] at k
    simp [Charge,Accrued,u,k]
  | some v =>
    have l := k
    rw [Accrued,u] at l
    have b := l.1.1
    have same : restate (book h w) f=f := by
      unfold restate
      rw [← b]
    rw [Charge,same]
    exact ⟨fun _ => b.trans eq.symm,k⟩

theorem preserved {h xs m f g w y}
    (valid : history h xs=true) (old : (w,y) ∈ run h m f g) :
    (w,y) ∈ calculate h xs m f g := by
  obtain ⟨part,p,⟨a,l,d⟩,e,k⟩ := (run_iff ..).mp old
  have ok : fromWire h m=some (w,y.share) := (wire_iff ..).mpr ⟨part,p,a,l.1,d⟩
  exact (calculate_iff ..).mpr
    ⟨(take_iff ..).mp (agrees valid ok),unchanged _ _ _ _ _ a e,k⟩

theorem priorCloses {h xs m w s} (ok : take h xs m=some (w,s))
    (v : volume h.debt.principal h.demand xs>0) :
    ∀ x z, fromWire h m≠some (x,z) := by
  obtain ⟨⟨_,_,_,_,n,t,b⟩,_⟩ := (take_iff ..).mp ok
  intro x z before
  have same : h.debt.principal=(book h x).payment.primary.b :=
    ((wire_iff ..).mp before).2.2.1.2.1
  have u : h.debt.principal.units=h.debt.due := congrArg Bond.units same
  have := (received_iff ..).mpr t
  omega
end Dogma.Personal.Transfer.HistoryBenefits.Delay
