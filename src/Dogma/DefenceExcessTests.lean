import Dogma.DefenceExcessProof
import Dogma.DefencePartTests
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1500000
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Over.Tests
open Arrangement Arrangement.Source Portion Trials

def again (t : Moment) (n:=1) :=
  {Trials.one with uid:=29,time:=t,what:={Trials.one.what with units:=n}}
def pair (t : Moment) (n:=1) := evidence [Trials.one,again t n]
def view (q : Nat) (p : Dossier) (h:=later) :=
  (Over.read cv actual h filed .claim each (ask q) Trials.second p .collection).map fun y =>
    (y.cash.credited,y.cash.extra,y.demand.credited,y.demand.extra,y.demand.openAmount,y.plea)

theorem preserved :
    check 59 later (pair ⟨7,1⟩) = none ∧
    view 59 (pair ⟨7,1⟩) = some (2,0,58,1,0,some .mayRaise) ∧
    view 59 (pair ⟨7,1⟩) (addressed later) = some (2,0,58,1,0,some .lost) ∧
    view 58 (pair ⟨7,1⟩) = some (2,0,58,0,0,some .mayRaise) ∧
    view 59 (pair ⟨8,0⟩) = none ∧
    view 59 (pair ⟨8,1⟩) = some (1,0,59,0,0,some .mayRaise) ∧
    view 57 (pair ⟨8,1⟩) = some (1,0,57,0,2,some .mayRaise) := by
  repeat' first | apply And.intro | rfl

theorem excess :
    view 61 evidence = some (0,0,60,1,0,some .mayRaise) ∧
    view 59 (pair ⟨7,1⟩ 59) = some (60,0,0,59,0,none) ∧
    view 59 (pair ⟨7,1⟩ 60) = some (60,1,0,59,0,none) ∧
    view 59 (pair ⟨7,1⟩ 60) (addressed later) = some (60,1,0,59,0,none) ∧
    view 0 (pair ⟨7,1⟩ 60) = none ∧
    view 59 (evidence [Trials.one,Trials.one]) = none ∧
    view 59 (evidence [{Trials.one with what:={Trials.one.what with recipient:=1}}]) = none ∧
    view 59 {(pair ⟨7,1⟩) with complete:=.unknown} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Alert.AfterPayment.Fraction.Over.Tests
