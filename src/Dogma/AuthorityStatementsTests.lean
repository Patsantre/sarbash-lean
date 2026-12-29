import Dogma.AuthorityStatements
import Dogma.AuthorityPresentedTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Dogma.Verification.CitizenWait.Share.Ranges.Presented.Statements.Checks
open Examples (file pay eight)
open Ranges.Tests (split)
open Presented.Tests (grant act protectedHere)

def yes := act 79
def denies := {yes with awaitingProof:=false}
def released := {yes with withheld:=false}
def onRecord (cs : List Conduct) := account (file false) 79 eight cs
def answer (cs : List Conduct) :=
  protection (grant 61) split true (file false) (pay 60) [] 79 true eight cs

theorem opposed :
    protectedHere (grant 61) 79 [yes,denies] = some true ∧
    onRecord [yes,denies]=.conflict ∧ answer [yes,denies]=none ∧
    onRecord [denies,yes]=.conflict ∧ answer [denies,yes]=none ∧
    onRecord [denies,released]=.conflict ∧ answer [denies,released]=none ∧
    onRecord [denies,denies]=.no ∧ answer [denies,denies]=none ∧
    onRecord []=.unknown ∧ answer []=none ∧
    onRecord [yes,yes]=.yes ∧ answer [yes,yes]=some true := by
  repeat' first | apply And.intro | rfl

theorem connected :
    answer [yes,{denies with document:=36}]=some true ∧
    answer [yes,{denies with unit:=80}]=some true ∧
    answer [yes,{denies with payee:=30}]=some true ∧
    answer [yes,{denies with observed:=⟨8,1⟩}]=some true ∧
    onRecord [{yes with document:=36}]=.unknown ∧
    account (file false) 69 eight [act 69]=.yes ∧
    protection (grant 61) split true (file false) (pay 60) [] 69 true eight [act 69] =
      some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Verification.CitizenWait.Share.Ranges.Presented.Statements.Checks
