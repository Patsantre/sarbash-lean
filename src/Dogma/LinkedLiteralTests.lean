import Dogma.LinkedLiteral
import Dogma.LinkedRefundTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 18500000
namespace Dogma.RefundDoubt.Other.Linked.Examples
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases

def missing := split (some true) (paid:=true) (kn:=none)
def received := split (some true) (paid:=true) (told:=none) (kn:=some true)

theorem twoReadings :
    positions known = none ∧ positions known quoteQ quiet .compareLiteral = some after17 ∧
    positions known author quiet .compareLiteral = none ∧
    code known = some (40,.excluded) ∧
    why known = some [(15,some .supported),(40,some .excluded)] ∧
    (report .compareLiteral .separate known quiet quoteQ).first =
      .error (.history (.primary (.recovery 40 (.condition .excluded)))) ∧
    (report .compareLiteral .separate known quiet quoteQ).reviewed =
      some (.error (.history (.primary (.recovery 40 (.condition .excluded))))) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem knowledge :
    positions received quoteQ early .compareLiteral = none ∧
    code missing = some (40,.unknown) ∧
    positions missing quoteQ quiet .compareLiteral = none ∧
    positions received quoteQ quiet .compareLiteral = some after17 ∧
    positions paid11 = some after17 ∧ positions paid11 quoteQ quiet .compareLiteral = some after17 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.RefundDoubt.Other.Linked.Examples
