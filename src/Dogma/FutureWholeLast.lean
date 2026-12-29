import Dogma.FutureWholeTests
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 32000
namespace Dogma.Cession.Prospect.FutureDescription.Whole.Examples
theorem lastUnit :
    (review first (story 5 99) req).object=some a ∧
    (review first (story 5 99) req).transfer.map (fun z => (z.2.part.acquired.b.key,z.2.part.acquired.b.units))=some (17,1) ∧
    delivery first (story 5 100) req=none ∧
    delivery silent (story 5 99) req=none ∧
    receipt onMove (story 5 99)=from18 ∧
    receipt first (story 5 99) ⟨req.1,false,100⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.FutureDescription.Whole.Examples
