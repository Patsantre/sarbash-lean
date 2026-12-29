import Dogma.AssumedRollTests
import Dogma.AssumptionMirrorTests
set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 15000000
namespace Dogma.Assumption.Roll.Past
open Defence
open Roll.Tests (join)

theorem price (f r p c u k v) (ok : Price.review f r p c u k=.ok v) :
    AtDate f c := by
  cases h : Price.raw f r p c u k with
  | ok z => exact ((Price.separated ..).mp h).1
  | error e => simp [Price.review,h,bind,Except.bind] at ok

def mirrored (i : Nat) (version:=4) :=
  Mirror.review (join (Defence.Tests.file .ordinary) ⟨4,i⟩ version)
    ⟨4,0⟩ ⟨4,0⟩ Mirror.Tests.counter 30
def legacy (i : Nat) (version:=4) (ls : List Aged.Plea:=[]) :=
  Aged.Tests.hearing (join (Aged.Tests.business ls) ⟨6,i⟩ version)
def limit (i : Nat) (ls : List Aged.Plea) :=
  Aged.decided (join (Aged.Tests.business ls) ⟨6,i⟩) ⟨6,0⟩ Aged.Tests.last none

theorem casesOfDate :
    mirrored 0=none ∧ mirrored 1=Mirror.Tests.twoSides .solidary ∧
    mirrored 0 5=Mirror.Tests.twoSides .solidary ∧
    legacy 0=none ∧ legacy 1=Aged.Tests.rest ∧ legacy 0 5=Aged.Tests.rest ∧
    legacy 0 4 [Aged.Tests.ask]=none ∧ legacy 1 4 [Aged.Tests.ask]=some (none,some (90,none)) ∧
    limit 0 []=none ∧ limit 0 [Aged.Tests.ask]=none ∧
    limit 1 []=some (90,.enforceable,Price.invoiceFor 90) ∧
    limit 1 [Aged.Tests.ask]=some (90,.timeBarred,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Roll.Past
