import Dogma.AwardCap
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000
namespace Dogma.Injury.Selection.Awards.Cap.Tests
open Obligations.Damages.PenaltyRecovery (Remedy Kind)
open Trials
open Examples (damages fee pay)
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair)
open Redress.Cap.Trials (law)
def charges := {pair with charge:={pair.charge with units:=2},loss:={pair.loss with units:=8}}
def view (w : Order) (k : Kind) (n : Nat) (b : Book := []) (ask := Remedy.damages)
    (l := law 5) (e := proveLoss 8) :=
  boundedClaims w .request t (day 6) b (filing 9 .filed ask) (some (term k)) e (some l) charges n
def record := damages 3 ++ [pay 4 2 (some 3)]
def fresh := pay 1 2 none :: damages 3
theorem three :
    view .after .offset 5 (fee 2)=[.offset] ∧ view .after .offset 6 (fee 2)=[] ∧
    view .before .offset 3 (fee 2)=[.offset] ∧ view .before .offset 4 (fee 2)=[] ∧
    view .after .cumulative 5 (fee 2)=[.cumulative] ∧ view .before .cumulative 6 (fee 2)=[] ∧
    view .after .alternative 5=[.chooseLoss] ∧ view .before .alternative 6=[] ∧
    view .after .alternative 1 (fee 1)=[] ∧
    view .before .exclusive 2 [] .penalty (law 0)=[.exclusive] ∧
    view .before .exclusive 1=[] ∧ view .after .offset 1 [] .damages (law 0)=[] := by
  repeat' first | apply And.intro | rfl

theorem actual :
    view .after .offset 2 record=[.offset] ∧ view .after .offset 3 record=[] ∧
    view .after .offset 1 fresh=[] ∧ view .after .offset 0 fresh=[.offset] ∧
    view .before .offset 1 record=[] ∧
    view .after .cumulative 2 record=[.cumulative] ∧
    view .after .alternative 3 record=[] ∧
    view .after .cumulative 0 (damages 6) .penalty=[] ∧
    view .after .cumulative 2 (damages 5) .penalty=[.cumulative] ∧
    view .after .cumulative 6 [] .damages {law 5 with area:=.activity 2}=[.cumulative] ∧
    view .after .cumulative 6 [] .damages {law 5 with area:=.activity 1}=[] := by
  repeat' first | apply And.intro | rfl
def restrict (n : Nat) :=
  view .after .cumulative n [] .damages {law 5 with actualOnly:=true}
    {proveLoss 8 with actual:=4,profit:=4}
theorem costs : restrict 4=[.cumulative] ∧ restrict 5=[] := by
  exact ⟨rfl,rfl⟩
end Dogma.Injury.Selection.Awards.Cap.Tests
