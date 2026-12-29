import Dogma.EstimateBothTests


set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Guarantee.EstimateBoth
open Match.Two (total)

theorem fullRange {p h z t free b r} (a : RiskFacts p h z t free b r) :
    (0<r.bankAfterRefund ↔ 0<z.claim ∧ free+min (overlap p z) b.free<total p.base+z.claim) ∧
    (r.bankAfterRefund=z.claim ↔ z.claim=0 ∨ free+min (overlap p z) b.free≤total p.base) ∧
    (0<r.refundGap ↔ b.free<overlap p z) := by
  obtain ⟨_,m,k⟩ := a
  rw [show overlap p z=z.together-p.base.debt.units from rfl]
  omega

theorem more {p h z t u free a b x y}
    (l : RiskFacts p h z t free a x) (r : RiskFacts p h z u free b y)
    (rise : a.free≤b.free) :
    y.refundGap ≤ x.refundGap ∧ y.bankAfterRefund ≤ x.bankAfterRefund ∧
      x.bankAfterRefund-y.bankAfterRefund≤b.free-a.free := by
  obtain ⟨_,q,g⟩ := l
  obtain ⟨_,c,d⟩ := r
  omega

namespace Tests
theorem threshold :
    evaluate (exampleAt 0)=some (standard ⟨normal,quiet,some ⟨false,100,50⟩⟩) ∧
    evaluate (exampleAt 1)=some (standard ⟨normal,quiet,some ⟨false,99,49⟩⟩) ∧
    evaluate (exampleAt 50)=some (standard ⟨normal,quiet,some ⟨false,50,0⟩⟩) ∧
    evaluate (exampleAt 51)=some (standard ⟨normal,quiet,some ⟨false,49,0⟩⟩) ∧
    evaluate (exampleAt 100)=evaluate (exampleAt 101) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Guarantee.EstimateBoth
