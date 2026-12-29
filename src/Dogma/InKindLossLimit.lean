import Dogma.InKindSaleTests


set_option autoImplicit false
namespace Dogma.Cession.InKindSale
open Tests
set_option maxRecDepth 12000
theorem edge : decision poor promise (proof 49) = some (claim 49) ∧
    decision poor promise (proof 50) = some (claim 50) ∧
    decision poor promise (proof 51) = some (claim 50) ∧
    decision full promise (proof 51) = some .notTriggered ∧
    decision poor promise .unknown = some .unmeasured ∧
    decision poor {promise with signer:=5} (proof 49) = some .checkPaper := by
    repeat' first | apply And.intro | rfl

end Dogma.Cession.InKindSale
