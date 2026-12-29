import Dogma.WholeReceipts
set_option autoImplicit false
namespace Dogma.Exchange.Batch.Whole

theorem single (o xs z t n h k)
    (q : totals o xs t=some z) (div : within o xs t (priceClaim o n)=true)
    (given : reserved o xs t .seller h=some k) :
    sue .accepted o {} xs t {} (priceClaim o n) h=some .pass ↔
      EventKeys.Unique (trialKeys xs {} h t) ∧ 0<n ∧ mature o z t=true ∧
      z.paid + k + n ≤ o.cash.units ∧ z.paid + n ≤ acceptedValue o z := by
  have money := (received_iff ..).mpr ((totals_iff ..).mp q).2.2
  have law := (author_rule o xs z t {} n).1
  simp only [sue_iff,← totals_iff,q,Option.some.injEq]
  simp only [div,true_and]
  simp [Passes,priceClaim,sued,basedOnAcceptance,input,money,given,law,and_assoc]




theorem full (o xs z t n) (q : totals o xs t=some z)
    (lotsOK : lots o xs t=true) (all : z.paid+n=o.cash.units) :
    sue .accepted o {} xs t {} (priceClaim o n) none=some .pass ↔
      EventKeys.Unique (trialKeys xs {} none t) ∧ 0<n ∧ mature o z t=true ∧ z.taken=o.lot.units := by
  obtain ⟨⟨p,_,_,bound,_⟩,u,v⟩ := (totals_iff ..).mp q
  have money := (received_iff ..).mpr v
  have div : within o xs t (priceClaim o n)=true := by
    simp [within,lotsOK,priceClaim,sued,money,all]
  rw [single _ _ _ _ n none 0 q div rfl]
  have eq := (parts _ _ _ _ q).1
  rw [(received_iff ..).mpr u] at bound
  have price : o.cash.units=o.lot.units*o.unitPrice := p.2.2.2.2.2
  have enough : o.cash.units ≤ acceptedValue o z ↔ z.taken=o.lot.units := by
    constructor
    · intro m
      have k : deficiency o z=0 := by omega
      have l := (Nat.mul_eq_zero.mp k).resolve_right (Nat.ne_of_gt p.2.1)
      omega
    · intro a
      rw [acceptedValue,a,←price]
      exact Nat.le_refl _
  simp only [Nat.add_zero,all,Nat.le_refl,true_and,enough]
end Dogma.Exchange.Batch.Whole
