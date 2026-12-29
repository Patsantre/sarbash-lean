import Dogma.ProfitAgreement
import Dogma.ProfitStepsTests
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
namespace Dogma.Injury.Preparation.Tests
open Production.Supply.Tests (both material)
open Production.Trials (ally)
open Redress.Fault.Trials (day)
def agreed := {ally with known:=day 4}
def order : Plant.Order := {both with pact:=[agreed]}
def keys : List Plant.Link := [⟨21,agreed⟩]

theorem connected :
    Plant.actions order=[agreed] ∧ Plant.record order agreed 21=booking ∧
    Plant.assess f order keys=some ([finding2,finding],some 30) ∧
    Plant.assess f order []=none ∧ Plant.assess emptyFile order []=none ∧
    Plant.assess f order (keys++keys)=none ∧
    Plant.assess f order [⟨22,agreed⟩]=none ∧
    Plant.assess f order [⟨21,{agreed with partner:=9}⟩]=none ∧
    Plant.assess {f with notes:=[finding2]} order keys=none ∧
    Plant.assess f material keys=none ∧
    Plant.assess emptyFile material []=some ([],none) ∧
    stronger f report=some true := by
  repeat' first | apply And.intro | rfl

theorem missingLink (ns n ks) :
    Plant.assess emptyFile order ks ≠ some (ns,n) := by
  intro a
  obtain ⟨l,_,_,q,k,_,_⟩ := Plant.mustRead _ _ _ _ _ agreed a (by decide)
  have r : ns=[] := (Plant.assess_iff .. |>.mp a).2.2.2.2.2.2.1.symm
  simp [r] at k
end Dogma.Injury.Preparation.Tests
