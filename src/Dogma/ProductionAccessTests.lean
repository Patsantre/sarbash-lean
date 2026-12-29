import Dogma.ProductionAccess
import Dogma.MissingMachineTests
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
namespace Dogma.Injury.Production.Supply.Tests
open Redress.Fault.Trials (day)
def examine (f : File) := assess f f.job.start
def rawNegative (f : File) :=
  Plan.evaluate f.job f.seen f.pact f.equipment f.switches f.complete f.job.start f.ordinary

theorem checked :
    rawNegative impossible=.prevented (day 3) ∧ examine impossible=.unresolved ∧
    examine access=.supported 30 ∧ examine {access with complete:=false}=.supported 30 ∧
    examine machine=.prevented (day 3) ∧
    examine {machine with complete:=false}=.unresolved ∧
    examine {access with tradeKnown:=⟨7,1⟩}=.unresolved ∧
    examine {machine with tradeKnown:=⟨7,1⟩}=.unresolved ∧
    assess machine (day 6)=.unresolved ∧ assess machine (day 5)=.prevented (day 5) := by decide
end Dogma.Injury.Production.Supply.Tests
