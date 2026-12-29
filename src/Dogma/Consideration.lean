import Dogma.TransferExtent



set_option autoImplicit false
namespace Dogma.Consideration
open Replacement

structure Record where
  contract : Bool
  isForValue : Option Bool
  events : Facts
  deriving Repr, DecidableEq

def presume (r : Record) : Option Bool :=
  if r.contract then some (r.isForValue.getD true) else none

theorem terms_iff (r : Record) (x : Bool) :
    presume r = some x ↔ r.contract = true ∧
    (r.isForValue = some x ∨ (r.isForValue = none ∧ x = true)) := by
  cases r with
  | mk c v e => cases c <;> cases v <;> cases x <;> simp [presume,Option.getD]

def compare (r : Record) := (presume r,covered r.events)

theorem separate :
    compare ⟨true,none,commissioned⟩ = (some true,100) ∧
    compare ⟨true,none,{commissioned with own:=none}⟩ = (some true,0) ∧
    compare ⟨true,some false,generous⟩ = (some false,0) ∧
    compare ⟨false,none,initiativePayment 100⟩ = (none,0) := by decide
end Dogma.Consideration
