import Dogma.InboxBasisCases
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

set_option maxHeartbeats 42000000
set_option maxRecDepth 43000

namespace Cases
open Only.Cases

def inspectAt (i : Integrated.Request) := (display .separate i late (q .receipt1238)).toList.bind fun a =>
    a.2.2.toOption.toList.bind fun ts => ts.bind fun y =>
    y.2.toOption.toList.bind fun k => k.bind fun u =>
    u.2.map fun w => (w.proposed,w.movements.map Model.Recourse.payment,w.fullForm,w.selected,w.received.fromDebtor)

def withRequest (i : Integrated.Request) (p : Path) :=
  {i with base:={i.base with offers:=[⟨20,.excess,p⟩]}}

theorem proposalAndMoney :
    inspectAt promised=[([.repeatRegress],[],false,some .repeatRegress,0)] ∧
    inspectAt at20=[([],[],false,none,0)] ∧
    inspectAt at30=[([],[],true,some .repeatRegress,0)] ∧
    inspectAt (partialCash (some false))=[([],[40],true,some .repeatRegress,40)] ∧
    inspectAt (finalCash (some false))=[([],[40,50],true,some .repeatRegress,100)] ∧
    inspectAt (withRequest at50 .repeatRegress)=[([.repeatRegress],[40,50],true,some .repeatRegress,100)] ∧
    result (withRequest at50 .refund)=none ∧
    result (withRequest (finalCash (some false)) .repeatRegress)=none := by
  repeat' first | apply And.intro | rfl

theorem threshold :
    cut .separate at30 late (q .receipt1238)=some (.certified,some [some [paper]]) ∧
    cut .separate at30 late (q .filing1239)=
      some (.certified,some [some [received 0 0 (.due 2 1 100 100)]]) ∧
    cut .separate (finalCash (some false)) late (q .filing1239)=
      some (prior,some [some [held 100]]) ∧
    testPair (mixed [⟨40,4,.repeatRegress⟩,⟨50,4,.refund⟩])=none := by
  repeat' first | apply And.intro | rfl

end Cases


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
