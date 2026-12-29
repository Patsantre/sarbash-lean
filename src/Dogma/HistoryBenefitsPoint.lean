import Dogma.HistoryBenefitsTests
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 30000
namespace Dogma.Personal.Transfer.HistoryBenefits.Tests
open Redress.Fault.Trials (no)
def half (v p : Nat) := showRun (wire 50) (missed no) (market v p)

theorem relief :
    half 49 9999=[(0,50,50,50,49,0,5050,0,0)] ∧
    half 49 10000=[(0,50,50,50,49,0,5050,0,0)] ∧
    half 49 10001=[(0,50,50,50,49,0,5050,0,1)] ∧
    half 50 10001=[(0,50,50,50,50,0,5050,0,5050)] ∧
    half 51 10001=[(0,50,50,50,50,1,5050,0,5050)] ∧
    half 101 10001=half 100 10001 := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.HistoryBenefits.Tests

namespace Dogma.Personal.Transfer.HistoryBenefits



theorem headroom {b m f g y} (ok : y ∈ reports b m f g) :
    0<y.after ↔ 0<y.accrued ∧
      (y.share.right.held-y.sale.toOld)*10000<g.cashScaled := by
  obtain ⟨_,_,_,_,_,_,_,_,p⟩ := protection ok
  have k := (p 1).trans (use_iff _ _ _ 1).symm
  exact k.trans (use_positive ..)

theorem saleBound {b m f g y} (ok : y ∈ reports b m f g)
    (x : y.share.right.held>g.proceeds) :
    y.sale.toNew=0 ∧ (0<y.after → 10000<g.cashScaled) := by
  obtain ⟨_,_,_,e,v,_⟩ := protection ok
  constructor
  · omega
  intro z
  have q := ((headroom ok).mp z).2
  omega
end Dogma.Personal.Transfer.HistoryBenefits
