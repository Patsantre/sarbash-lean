import Dogma.SuretyFeeTests

set_option autoImplicit false
namespace Dogma.SuretyFee.TwoFees
open Tests PactMotive.Tests


def first := Exchange.sent (cash 10).duty 6 4 ⟨6,0⟩
def last := Exchange.sent (cash 10).duty 4 5 ⟨6,1⟩
theorem installments :
    run ten plan10 cut [debt10,first] =
      some ⟨tenText,none,6,[],none,outstanding⟩ ∧
    run ten plan10 cut [debt10,first,last] =
      some ⟨tenText,none,10,[],none,outstanding⟩ ∧
    run ten plan10 cut [debt10,first,{last with deal := 29}] =
      some ⟨tenText,none,6,[{last with deal := 29}],none,outstanding⟩ ∧
    run ten plan10 cut [debt10,first,{last with uid := first.uid}] = none ∧
    run ten plan10 cut [debt10,last,first] = none ∧
    checkAt (split 0 1) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.SuretyFee.TwoFees
