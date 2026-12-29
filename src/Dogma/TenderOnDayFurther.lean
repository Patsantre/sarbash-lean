import Dogma.TenderOnDayTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4400000
namespace Dogma.Foreign.HelperBasis.TenderOnDay.Tests
open HelperBasis.Tests (silent)
open Ahead.Probe (undecided)
theorem morePositions :
    read (calendar 1)=some (.due,silent) ∧
    read (calendar 41) .listed=some (.due,undecided) ∧
    read (precise 41) .listed=some (.due,silent) ∧
    read {calendar 41 with file.personal:=[.essence]} =
      some (.due,{silent with mode:=.mayDecline}) ∧
    read {calendar 41 with file.excuseDelay:=true} .listed=read (calendar 41) .listed := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.HelperBasis.TenderOnDay.Tests
