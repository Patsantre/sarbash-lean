import Dogma.WaiverPathsTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
namespace Dogma.Mercy.WaiverPaths.Tests



theorem lastUnit :
    sheet [pay 39 1,cert 2,pay 22 3] = some (some (pos 2),⟨30,60,0,1⟩) ∧
    sheet [pay 39 1,cert 2,pay 22 2] = some (some (pos 2),⟨29,61,0,0⟩) ∧
    sheet [pay 39 1,pay 22 2,cert 2] = sheet [pay 39 1,cert 2,pay 22 2] ∧
    sheet [pay 39 1,cert 2,pay 21 3] = some (some (pos 2),⟨30,60,0,0⟩) ∧
    sheet [pay 39 1,cert 2,pay 21 2] = sheet [pay 39 1,cert 2,pay 21 3] ∧
    release (file [pay 39 1,cert 2,pay 22 2]) cut = some (pos 2,29) := by
  repeat' first | apply And.intro | rfl
end Dogma.Mercy.WaiverPaths.Tests
