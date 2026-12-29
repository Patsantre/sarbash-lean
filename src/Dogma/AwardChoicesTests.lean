import Dogma.AwardChoices
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
namespace Dogma.Injury.Selection.Awards.Ways.Tests
open Obligations.Damages.PenaltyRecovery (Remedy Kind)
open Trials
open Examples (file fee damages answer)
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair)
def see (src : Source) (k : Remedy) (n : Nat) (b : Book := []) (lock := Lock.request) :=
  possible .accrued lock t (day 6) b (filing 9 .filed k) (some src) (proveLoss 40) pair n
def atLaw (k : Kind) := {term k with basis:=.law 16}
theorem instead :
    see (term .exclusive) .penalty 15=[.exclusive] ∧
    see (atLaw .exclusive) .damages 1=[] ∧
    see (term .exclusive) .damages 0=[] ∧
    see (term .cumulative) .damages 40 (fee 15)=[.cumulative] ∧
    see (atLaw .cumulative) .penalty 15 (damages 40)=[.cumulative] ∧
    see (term .cumulative) .damages 41 (fee 15)=[] ∧
    see (term .offset) .damages 40 (fee 15)=[] ∧
    see (term .offset) .damages 25 (fee 15)=[.offset] ∧
    see {atLaw .exclusive with affected:=8} .damages 25=[.offset] ∧
    see {atLaw .cumulative with applies:=.conflict} .penalty 15=[] := by
  repeat' first | apply And.intro | rfl

def pending := [file .penalty 2]
theorem lock :
    see stated .penalty 15=[.choosePenalty] ∧
    see (atLaw .alternative) .damages 40=[.chooseLoss] ∧
    see stated .damages 40 pending=[] ∧
    see stated .damages 40 pending .recovery=[.chooseLoss] ∧
    answer pending .damages 40 (some stated) .accrued .recovery=false ∧
    see stated .damages 40 (fee 1) .recovery=[] ∧
    see stated .penalty 1 (damages 1) .recovery=[] ∧
    see stated .penalty 14 (fee 1) .recovery=[.choosePenalty] ∧
    see stated .penalty 15 (fee 1) .recovery=[] ∧
    see stated .damages 39 (damages 1) .recovery=[.chooseLoss] := by
  repeat' first | apply And.intro | rfl

def unsure := {atLaw .cumulative with applies:=.unknown}
theorem uncertainty :
    see unsure .damages 25=[.offset,.cumulative] ∧
    see unsure .damages 26=[.cumulative] ∧
    answer [] .damages 25 (some unsure) .accrued=true ∧
    answer [] .damages 26 (some unsure) .accrued=false ∧
    see {unsure with applies:=.no} .damages 26=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Selection.Awards.Ways.Tests
