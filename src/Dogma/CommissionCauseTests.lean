import Dogma.CommissionJournalsTests
import Dogma.CommissionCause
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 35000
namespace Dogma.ByLaw.Failure.Cause.Tests
open Failure.Example
def uncertain := {x with declared:=.pending,instruction:=no}

theorem missing :
    value uncertain=none ∧ inspectAt uncertain now later=beforeBoth ∧
    inspectAt {x with declared:=.pending,intended:=no} now later=beforeBoth ∧
    inspectAt {x with declared:=.pending} now later=none ∧
    inspectAt {uncertain with instruction:=.pending} now later=none ∧
    inspectAt {uncertain with money:=[cash,cash 26]} now later=none ∧
    inspectAt {uncertain with deliveries:=[supply 4 7 3]} now later=none ∧
    inspectAt {uncertain with principal:=6} now later=none ∧
    inspectAt {uncertain with instruction:=.decided false ⟨6,2⟩} now later=none ∧
    inspectAt {uncertain with instruction:=.decided false ⟨6,2⟩} now ⟨6,2⟩=beforeBoth := by
  repeat' first | apply And.intro | rfl

def fact : Option Bool → Fact
  | none => .pending
  | some true => yes
  | some false => no
def trial (a b c : Option Bool) :=
  inspectAt {x with declared:=fact a,intended:=fact b,instruction:=fact c} now later

def expected (a b c : Option Bool) :=
  if some false ∈ [a,b,c] then beforeBoth
  else if none ∈ [a,b,c] then none else afterBoth

theorem combinations (a b c : Option Bool) : trial a b c=expected a b c := by
  cases a <;> cases b <;> cases c <;> repeat' first | rfl | cases ‹Bool›
end Dogma.ByLaw.Failure.Cause.Tests
