import Dogma.AfterBurdenTests
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Guarantee.Main.AfterBurden




theorem total {h t z} (p : evaluate h t=some z) :
    z.bank + burden z + z.recovered = h.opening.payment.what.units + z.initiation ∧
    (burden z=z.initiation ↔ z.recovered=z.covered) ∧
    (burden z=0 ↔ z.recovered=z.covered ∧ z.initiation=0) := by
  have k := conservation p
  unfold burden
  omega

theorem twoDays {h t u z a} (p : evaluate h t=some z) (q : evaluate h u=some a) :
    z.bank + burden z = a.bank + burden a ↔
      z.initiation + a.recovered = a.initiation + z.recovered := by
  have i := (total p).1
  have j := (total q).1
  omega

namespace Example
def refundAt (n : Nat) := ((evaluate (withReturn costs (refund n)) (pos 7)).map fun z =>
  (z.bank,burden z,z.recovered,includingFinance z,z.available))
theorem residual :
    refundAt 39=some (60,7,39,some 10,some 1) ∧
    refundAt 40=some (60,6,40,some 9,some 0) ∧ refundAt 41=none ∧
    (evaluate (withReturn quiet (refund 40)) (pos 7)).map burden=some 0 ∧
    (evaluate (withReturn suit (refund 40)) (pos 7)).map burden=some 0 ∧
    (evaluate (withReturn costs (refund 40)) (pos 6)).map burden=some 46 := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.Guarantee.Main.AfterBurden
