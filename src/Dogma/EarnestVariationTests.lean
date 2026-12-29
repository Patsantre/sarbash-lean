import Dogma.EarnestOptions
import Dogma.EarnestRightTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Earnest.Right.Clause.Example
open Paper.Example (basket)
open Right.Example (buyer seller y cut)

def halfPrice : Pact := ⟨7,1,2,true,.half,⟨1,1⟩⟩
def before (b : Incident) (p : Pact) (k : Base) (i : IntentFinding) :=
  altered basket b ⟨8,3⟩ cut cut p .author k i
def smaller : Account := ⟨2,1,⟨10,0,5⟩,5,2,1⟩

theorem choices :
    before buyer halfPrice .original .absence=some ⟨1,2,⟨5,5,0⟩,5,2,1⟩ ∧
    before seller halfPrice .original .absence=some smaller ∧
    before seller halfPrice .reduced .absence=some {smaller with extra:=10} ∧
    before seller halfPrice .openQuestion .absence=none ∧
    before {seller with damages:=5} halfPrice .openQuestion .absence=some {smaller with extra:=0} ∧
    before seller halfPrice .original .intentional=some y ∧
    before seller halfPrice .original .unknown=none ∧
    before seller {halfPrice with style:=.cumulative} .original .unknown=some {y with extra:=15} ∧
    before seller {halfPrice with receiver:=3} .original .absence=none ∧
    before seller {halfPrice with contract:=6} .original .absence=none ∧
    before seller {halfPrice with agreed:=false} .original .absence=none := by
  repeat' first | apply And.intro | rfl

def later := {seller with established:=⟨8,6⟩}
theorem dates :
    before later {halfPrice with made:=⟨8,2⟩} .original .intentional=some y ∧
    before later {halfPrice with made:=⟨8,3⟩} .original .intentional=none ∧
    before later {halfPrice with made:=⟨8,4⟩} .original .intentional=some smaller ∧
    before later {halfPrice with made:=⟨9,2⟩} .original .absence=none ∧
    altered basket seller ⟨8,4⟩ cut cut halfPrice .author .original .absence=none ∧
    altered basket seller ⟨8,3⟩ cut cut halfPrice .text .original .absence=some y := by
  repeat' first | apply And.intro | rfl

theorem alternatives :
    variants basket seller ⟨8,3⟩ cut cut halfPrice .author .openQuestion .unknown=
      [(.original,.absence,some smaller),(.reduced,.absence,some {smaller with extra:=10}),
       (.original,.intentional,some y),(.reduced,.intentional,some y)] ∧
    variants basket seller ⟨8,3⟩ cut cut halfPrice .author .reduced .intentional=
      [(.reduced,.intentional,some y)] := by
  exact ⟨rfl,rfl⟩
end Dogma.Earnest.Right.Clause.Example
