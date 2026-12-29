import Dogma.GuaranteeIdentifiers
import Dogma.GuaranteeProofOfCopiesTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 23000
namespace Dogma.Guarantee.Cost.Audit.Identifiers.Example
open NumberedTests (twice recorded)
open Cost.Trials (usual coveredByBank)
open Call (act)
open Call.Bundle.Trial (k pack)
open Ledger (money)
def record (z : Ledger.History) := {twice [act,k] with history:=z}
def check (z : Ledger.History) (s := System.localKeys) (p := usual) :=
  Identifiers.compare s .term .demand (record z) recorded p 1
def one (n : Nat) := money n 12 1 8 100
def part := money 1 12 1 8 99
def last (n : Nat) := money n 12 2 8 1
def settled := (some 100,some true,some (true,100))
def unanswered : Option Nat × Option Bool × Option (Bool × Nat) := (none,none,none)
theorem localNumbers :
    check [one 8]=settled ∧ check [one 9]=settled ∧
    check [one 8] .shared=unanswered ∧ check [one 9] .shared=settled ∧
    check [part,last 8]=settled ∧ check [part,last 8] .shared=unanswered ∧
    check [part,last 1]=unanswered ∧ check [part,last 1] .shared=unanswered ∧
    check [part]=(some 99,some false,some (false,99)) ∧
    check [part,money 8 12 2 9 1]=unanswered ∧
    check [one 8] .localKeys coveredByBank=(some 0,some true,some (true,100)) ∧
    Identifiers.compare .localKeys .term .demand
      {record [one 8] with requests:=[pack [act,k],pack [act,k]]} recorded usual 1=unanswered := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Cost.Audit.Identifiers.Example
