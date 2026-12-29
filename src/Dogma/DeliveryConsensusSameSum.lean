import Dogma.DeliveryConsensusTests


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.DeliveryConsensus.Tests

theorem sameTotal :
    result (amounts 5 30) = (.one (true,true),.one 0,.one 0,.one 0) ∧
    result (amounts 6 29) = (.one (false,false),.missing,.one 1,.one 1) ∧
    result (amounts 4 31) = (.one (false,false),.missing,.one 1,.one 1) ∧
    (report (amounts 6 29)).lines.map (fun l => l.current) = [⟨5,0,1⟩,⟨29,1,0⟩] ∧
    (report (amounts 5 30)).lines.map (fun l => l.current) = [⟨5,0,0⟩,⟨30,0,0⟩] := by
  repeat' first | apply And.intro | rfl

end Dogma.DeliveryConsensus.Tests
