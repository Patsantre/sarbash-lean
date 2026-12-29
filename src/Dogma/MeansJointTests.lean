import Dogma.MeansJointCall
import Dogma.MeansCalledTests
import Dogma.MeansSeveralTests


set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Secondary.Means.Instant.Several.Joint.Trial
open Instant.Test (item)
open Called.Tests (direct seven demand later)
open Several.Tests (file separate)
def press := {demand with protested:=true}
def a (d : Facts) := {d with opposite:=Means.Trials.passive 43}
def b (d : Facts) (n : Nat) := {d with opposite:=(Several.Tests.next n).opposite}
def inventory (d : Facts) (t : Moment) (n z : Nat) :=
  let w := item 0 (a d)
  let r := {w with bank:=⟨{w.bank.order with atTime:=t},{w.bank.funds with atTime:=t}⟩}
  file r [.net (b d n)] [Several.Tests.separate "A" (.net (a d)),Several.Tests.separate "B" (.net (b d n)),
    Several.Tests.separate "C" (.bank r.bank)] {Presentation.send z with time:=t}
def caseOf (t : Moment) (n : Nat) (z := 1) := inventory press t n z
def figures (w : Called.Calendar) (f : File) :=
  (run w .uncovered f).map fun r =>
    [r.gate,r.cash,r.net,r.left,r.available,r.limits.block.lo,r.limits.block.hi]
def gate (t : Moment) (w := seven) :=
  (run w .uncovered (caseOf t 57)).map (·.gate)
theorem joined :
    Called.examine seven {} (caseOf later 57).docket (caseOf later 57).demand=some .yes ∧
    Several.examine .uncovered (caseOf later 57)=none ∧
    figures seven (caseOf later 57)=some [100,0,0,100,100,0,0] ∧
    examine seven .uncovered (caseOf later 57)=some .no ∧
    examine seven .complete (caseOf later 57)=some .no ∧
    examine seven .exhaust (caseOf later 57)=some .no := by
  repeat' first | apply And.intro | rfl
theorem boundary :
    figures seven (caseOf later 56)=some [100,0,0,100,99,1,1] ∧
    examine seven .uncovered (caseOf later 56 1)=some .yes ∧
    examine seven .uncovered (caseOf later 56 2)=some .no ∧
    examine seven .exhaust (caseOf later 56 1)=some .no ∧
    examine seven .complete (caseOf later 56 2)=some .yes ∧
    figures seven (caseOf later 58)=some [100,0,0,100,100,0,0] := by
  repeat' first | apply And.intro | rfl
theorem days :
    gate ⟨5,8⟩ direct=some 0 ∧ gate ⟨5,9⟩ direct=none ∧
    Called.pre direct (caseOf ⟨5,9⟩ 57).docket ⟨5,9⟩=some 0 ∧
    Presentation.good (caseOf ⟨5,9⟩ 57).docket (caseOf ⟨5,9⟩ 57).demand=false ∧
    gate ⟨5,10⟩ direct=some 100 ∧
    gate ⟨5,10⟩=some 0 ∧ gate ⟨9,999⟩=some 0 ∧ gate ⟨10,0⟩=some 100 ∧
    examine seven .uncovered (caseOf ⟨9,999⟩ 56)=some .no := by
  repeat' first | apply And.intro | rfl
def dup :=
  let f := caseOf later 57
  {f with extra:=[.net (a press)]}
def stale :=
  let f := caseOf later 57
  {f with inventory:=(caseOf later 56).inventory}
theorem links :
    examine seven .uncovered dup=none ∧ examine seven .uncovered stale=none ∧
    examine seven .uncovered (inventory {press with otherRight:=.unknown} later 57 1)=none ∧
    examine seven .uncovered (inventory {press with otherRight:=.no} later 57 1)=some .yes := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Several.Joint.Trial
