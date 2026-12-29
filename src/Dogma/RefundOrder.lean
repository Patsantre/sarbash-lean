import Dogma.ReadingLimits



set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000
namespace Dogma.Pilot
open Life Life.Ledger Mixed Revision Revision.Integrated Revision.Integrated.Tests

def swapGrounds (ownTwice := false) (regressTwice := false) : Request :=
  let q := vova 2 true false ownTwice regressTwice
  let b := q.base.story
  let es := b.raw.events.map fun e =>
    if e.id == 6 then {e with id := 7,order := 7} else e
  let rs := b.rules.reimbursements.map fun r =>
    if r = ⟨6,3,.refund⟩ then ⟨7,3,.refund⟩ else r
  {q with base := {q.base with story := {b with raw := {b.raw with events := es}
                                                rules := {b.rules with reimbursements := rs}}}
          payouts := back :: q.payouts}

theorem reversed_returns :
    (Integrated.evaluate swapGrounds strict).toOption.map balanceV =
      some ([1,2,3,4,5,6,7],0,1,1,some 0,some 0,1,0,-1) ∧
    (Integrated.evaluate swapGrounds strict).toOption.map Report.history =
      (Integrated.evaluate vova strict).toOption.map Report.history ∧
    run (swapGrounds true false) = .error (.history (.primary (.recovery 8 (.aboveLimit 0)))) ∧
    run (swapGrounds false true) = .error (.history (.payment ⟨8,4,.aboveLimit 0⟩)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Pilot
