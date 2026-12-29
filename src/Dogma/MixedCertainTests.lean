import Dogma.MixedCertain
import Dogma.MixedBasisTests
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Redress.Shared.Division.Basis.Tests
open Division.Tests (one nothing shared clear quarter q law issue)
open Money.Tests (paid rest)
open Shared.Trials (context theft)
open Fault.Trials (day)
def uncertain := issue {theft with blame:=.unknown} .no .no
def missing := issue {theft with blame:=.conflict} .no .no
def immaterial := issue {theft with creditorCaused:=false,blame:=.unknown} .unknown .unknown
def reading (x : Hearing) (p : Powers) (n : Nat) (r:=Reading.finding) :=
  settle r context x p quarter (only n) (day 8) [paid,rest]
def provisional (x : Hearing) (n : Nat) :=
  pay .finding context x quarter (only n) (day 8) [paid,rest]

theorem alternatives :
    provisional uncertain 0=[(nothing,clear,⟨0,1,0⟩)] ∧
    provisional uncertain 2=[(one,shared,⟨2,0,1⟩)] ∧
    reading uncertain shared 2=none ∧ reading uncertain clear 0=none ∧
    reading immaterial clear 0=some ⟨0,1,0⟩ ∧
    reading missing clear 0=none ∧ reading missing shared 2=none ∧
    reading q shared 2=some ⟨2,0,1⟩ ∧ reading q clear 0=none ∧
    reading silent shared 2=none ∧ reading silent shared 2 .presumption=some ⟨2,0,1⟩ ∧
    reading law shared 2=some ⟨2,0,1⟩ ∧
    reading {law with assessment:=uncertain.assessment} shared 2=none ∧
    reading q shared 3=none ∧
    settle .finding context q shared quarter (only 2) (day 8) [paid,paid]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Basis.Tests
