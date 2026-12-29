import Dogma.PactReservationTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace Dogma.Guarantee.Revision.Pact.Reservation.Tests

theorem ceilingEdges :
    statement (consent down 3) (justWire 60) endDay .words =
      some (⟨60,20,0⟩,some ⟨60,60,9,3⟩) ∧
    statement (consent down 3) (justWire 61) endDay .words =
      some (⟨61,19,0⟩,some ⟨61,60,9,3⟩) ∧
    statement down (justWire 61) endDay .words =
      some (⟨61,19,0⟩,some ⟨61,61,7,11⟩) ∧
    statement (consent down 3) (justWire 80) endDay .words =
      some (⟨80,0,0⟩,some ⟨80,60,9,3⟩) ∧
    statement down (justWire 80) endDay .words =
      some (⟨80,0,0⟩,some ⟨80,80,7,11⟩) ∧
    statement (consent down 3) (justWire 81) endDay .words = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision.Pact.Reservation.Tests
