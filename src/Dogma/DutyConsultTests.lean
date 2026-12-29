import Dogma.DutyConsult
import Dogma.LiveTrials
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 19000
namespace Dogma.Repeat.Consult.Tests
open Life Life.Ledger Mixed Revision Integrated Common Dogma.Repeat.Tests.Live
open Integrated.Tests Comparison

def changed (cap paid : Nat) :=
  form 3 [contract cap,tick 3 (.paid 2 1 2 paid),tick 4 (.paid 4 1 2 1)]

theorem adjacent :
    summary (changed 1 2) 3 = some (false,false,.noDischarge) ∧
    summary (changed 1 3) 3 = some (true,true,.live 1) ∧
    summary (changed 0 3) 3 = some (true,false,.exhausted) ∧
    summary (changed 1 3) 4 = some (false,false,.noDischarge) ∧
    summary beforeConsent 8 = some (true,false,.unresolved .consentOpen) ∧
    summary expired 8 = some (true,false,.excluded .noTimelyConsent) ∧
    summary (form 1 (issued ++ [selfN 9,agree,next])) 9 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Consult.Tests
