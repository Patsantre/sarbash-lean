import Dogma.ImmediateAlternatives
import Dogma.ImmediateCutTests
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

namespace Check
open Pilot Positions.Tests
def compareAt (s : Packet) (v := Trigger.delivery) :=
  (compareReadings (shifted 1) request s v).toOption.map fun z =>
    z.2.2.map fun y => (y.toPayment.regress,y.linkedRegress,y.linkedRefund,y.independentRefund)

theorem readingsSeparate :
    compareAt early=some [(true,.openTerm,.openTerm,true)] ∧
    compareAt (given [])=some [(true,.shown,.shown,true)] ∧
    compareAt last=some [(true,.excluded,.excluded,true)] ∧
    compareAt (given [item 5 .unknown])=some [(true,.lack,.lack,true)] ∧
    compareAt (given [item 5 .conflict])=some [(true,.clash,.clash,true)] ∧
    compareAt (given [item 3 .yes])=some [(false,.excluded,.excluded,true)] ∧
    compareAt last .dispatch=some [(false,.excluded,.excluded,true)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Check
end Dogma.Repeat.Immediate
