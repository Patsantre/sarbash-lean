import Dogma.AwardGap
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 16000
namespace Dogma.Indemnify.Increase.AwardGap.Tests

def d (n : Nat) : Moment := ⟨n,0⟩
def w : Window := ⟨d 8,d 12,.incurred,.direct⟩
def ab : Parties := ⟨⟨1,false,true,false⟩,⟨2,false,true,false⟩,.ordinary,.standalone⟩
def pact (limit : Option Nat) : Agreement :=
  ⟨ab,31,4,7,1,d 2,true,.restriction 40,1,.own 24,.fraction 10000 limit⟩
def event : Incident := ⟨12,31,1,.restriction 40,d 3,true,false,false⟩
def loss : Loss := ⟨32,36,12,31,1,.restriction 40,d 3,2,.own 24,1,d 4,d 5,d 6,true,true,100,0,⟨1,2,4,7⟩⟩
def gross : Contribution := ⟨2,12,some .gross,true,20,false,⟨d 9,.yes⟩⟩
def intent := {gross with degree:=some .deliberate}
def record (limit : Option Nat) (n : Nat) (k : Nat) (c := gross) : File :=
  ⟨pact limit,event,true,some (d 9),c,some ⟨31,12,7,n,k,d 10⟩⟩
def view (f : File) (o := Order.causal) (a := w) :=
  Record.examine .claimant o f a [loss] none
def gaps (f : File) := comparison f w [loss] none
def cap (k : Nat) (c := gross) := record (some 80) 80 k c

theorem distinguish :
    view (record none 100 100)=some (.adjudicated 100 100) ∧
    gaps (record none 100 100)=some ⟨0,0,0⟩ ∧
    view (record none 100 79)=none ∧ gaps (record none 100 79)=some ⟨0,21,21⟩ ∧
    view (cap 80)=some (.adjudicated 80 80) ∧ gaps (cap 80)=some ⟨20,0,20⟩ ∧
    view (cap 79)=none ∧ gaps (cap 79)=some ⟨20,1,21⟩ ∧
    view (cap 79) .difference=none ∧ view (cap 79) .noFormula=none ∧
    view (cap 81)=none ∧ gaps (cap 81)=none := by
  repeat' first | apply And.intro | rfl

theorem alternatives :
    view (record none 100 80 intent)=some (.adjudicated 100 80) ∧
    view (record none 100 79 intent)=none ∧
    view (cap 79 intent) .causal=none ∧ view (cap 80 intent) .causal=some (.adjudicated 80 80) ∧
    view (cap 79 intent) .noFormula=some (.adjudicated 80 79) ∧
    view (cap 79 intent) .difference=some (.adjudicated 80 79) ∧
    view (cap 60 intent) .difference=some (.adjudicated 80 60) ∧
    view (cap 59 intent) .difference=none ∧
    view (cap 59 intent) .noFormula=some (.adjudicated 80 59) ∧
    view (cap 79 intent) .difference {w with seen:=d 9}=some (.awaitingAct 80 .waiting) ∧
    view (cap 79 {intent with finding:=⟨⟨9,1⟩,.yes⟩}) .difference=none := by
  repeat' first | apply And.intro | rfl

theorem known :
    onFile .difference (cap 79 intent) {w with seen:=d 9} [loss] none=none ∧
    onFile .causal (cap 79 intent) w [loss] none=none ∧
    onFile .difference (cap 79 intent) w [loss] none=some (80,79,⟨20,1,21⟩) ∧
    onFile .difference (cap 79 gross) w [loss] none=none ∧
    onFile .causal (record none 100 80 intent) w [loss] none=some (100,80,⟨0,20,20⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Indemnify.Increase.AwardGap.Tests
