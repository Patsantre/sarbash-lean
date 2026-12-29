import Dogma.LaterBargainTests
namespace Dogma.Redress.Cap.LaterBargain
open Tests
set_option maxHeartbeats 1900000
set_option maxRecDepth 8400
theorem pocket : outcome {basic with cash := fun _ => 10} = [(.void,80,.outside,60,true,true,false,true)] ∧
    outcome {basic with cash := fun _ => 9} = [(.void,80,.outside,60,true,true,false,false)] ∧
    options trial {basic with cash := fun _ => 9} .creditor t3 = [walk] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cap.LaterBargain
