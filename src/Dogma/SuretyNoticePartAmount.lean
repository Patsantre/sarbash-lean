import Dogma.SuretyNoticePartTests

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000
namespace Dogma.SuretyNoticePart.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open Assumption.Protection.Backup.Tests SendThenReply SendThenReply.Tests
open Life.Surety

theorem three :
    protection sentAct {moved with file := paid 6 3} = yes 67 ∧
    protection receivedAct {moved with file := paid 6 3} = no ∧
    protection receivedAct {base with file := paid 6 3} = yes 67 := by
  repeat' first | apply And.intro | rfl
end Dogma.SuretyNoticePart.Tests
