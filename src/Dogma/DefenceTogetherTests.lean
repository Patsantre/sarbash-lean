import Dogma.DefenceTogetherProof
import Dogma.DefenceExcessTests
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 2000000
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Parallel.Examples
open Arrangement Arrangement.Source Portion Trials
open Over.Tests (again pair)

def view (q : Nat) (p : Dossier) (h:=later) :=
  (read cv actual h filed .claim each (ask q) Trials.second p .collection).map fun e =>
    (e.2.cash.credited,e.2.demand.credited,e.2.demand.extra,e.2.plea)
def same := pair ⟨6,0⟩

theorem twins :
    Over.Tests.view 59 same = none ∧
    view 59 same = [(2,58,1,some .mayRaise)] ∧
    view 59 (evidence [again ⟨6,0⟩,Trials.one]) = view 59 same ∧
    view 59 (evidence [again ⟨6,0⟩ 2]) = view 59 same ∧
    view 59 (evidence [Trials.one,Trials.one]) = [] ∧
    view 59 (evidence [Trials.one,{Trials.one with time:=⟨8,0⟩}]) = [] ∧
    view 59 {same with complete:=.unknown} = [] ∧
    view 59 same (addressed later) = [(2,58,1,some .lost)] := by
  repeat' first | apply And.intro | rfl

theorem atFiling :
    view 59 (pair ⟨8,0⟩) = [(2,58,1,some .mayRaise),(1,59,0,some .mayRaise)] ∧
    view 59 (pair ⟨8,0⟩ 59) = [(60,0,59,none),(1,59,0,some .mayRaise)] ∧
    view 59 (pair ⟨7,0⟩ 59) = [(60,0,59,none)] ∧
    view 59 (pair ⟨8,1⟩ 59) = [(1,59,0,some .mayRaise)] ∧
    view 59 (evidence [{Trials.one with time:=⟨8,0⟩},again ⟨8,0⟩ 2]) =
       [(3,57,2,some .mayRaise),(1,59,0,some .mayRaise),
        (2,58,1,some .mayRaise),(0,59,0,some .mayRaise)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.AfterPayment.Fraction.Parallel.Examples
