import Dogma.WrongfulDemandTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4600000
namespace Dogma.Cession.WrongfulDemand.Tests
open OwnDelivery.Tender.Later.Examples (compensation)
theorem oneUnit :
    checkAt base {charge with without:=6}=some {full with damages:=some {compensation with units:=1}} ∧
    checkAt base {charge with without:=6,necessary:=.unknown}=some noSum ∧
    checkAt base {charge with without:=6,replyTo:={demand with uid:=91}}=some noSum := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.WrongfulDemand.Tests
