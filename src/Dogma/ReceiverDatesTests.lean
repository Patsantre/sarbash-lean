import Dogma.ReceiverDates
import Dogma.ReceiverTests
set_option autoImplicit false
set_option maxHeartbeats 7400000
namespace Dogma.Redress.Cooperate.Receiver.Tests
open Fault.Trials (day yes no)
def early : Fault.Finding := ⟨day 1,.yes⟩
def onDay : Fault.Finding := ⟨day 3,.yes⟩
def first (a b : Fault.Finding) : Delegate :=
  {third 33 b with since:=⟨2,1⟩,proof:={owner with who:=33,acts:=⟨a,b⟩}}
def both := first early early
def earlier := {fire with extraordinary:=⟨day 2,.yes⟩,unavoidable:=⟨day 2,.yes⟩}
def helper (d : Delegate) (e : Fault.Event) :=
  {d with proof:={d.proof with event:=some e}}

theorem meetings :
    test [both] 7=some (4,.unknown,none) ∧ test [both]=paid ∧
    test [first onDay early]=paid ∧ test [first early onDay]=paid ∧
    test [first onDay onDay]=clear ∧ test [first yes yes]=clear ∧
    test [third 36 yes,both]=paid ∧ test [both,third 36 yes]=paid ∧
    test [both,third 36 no]=paid ∧
    excuse {owner with acts:=⟨early,early⟩}=paid ∧
    excuse {owner with acts:=⟨onDay,onDay⟩}=clear ∧
    test [first ⟨day 3,.conflict⟩ onDay]=some (4,.conflict,none) := by
  repeat' first | apply And.intro | rfl

theorem eventEvidence :
    test [helper both earlier]=clear ∧
    test [helper both {earlier with makesImpossible:=⟨⟨2,9⟩,.yes⟩}]=paid ∧
    test [helper both {earlier with makesImpossible:=onDay}]=clear ∧
    test [helper both {earlier with makesImpossible:=⟨day 9,.yes⟩}]=paid ∧
    test [helper both {earlier with obligation:=10}]=paid ∧
    test [helper both {earlier with stop:=some (day 3)}]=paid := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cooperate.Receiver.Tests
