import Dogma.GuaranteeCounterDay
import Dogma.GuaranteeCounterTests
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Autonomy.Counter.Day.Tests
open Counter.Trial (direct origin approve)
def atEnd (x : File) (t : Moment) : File :=
  {x with pact:={x.pact with quantity:=11}, notice:={x.notice with time:=⟨20,4⟩,what:={x.notice.what with received:=some t,amount:=7}}}
def t : Moment := ⟨21,1⟩
def good := atEnd Counter.Trial.direct ⟨20,5⟩
def late := atEnd Counter.Trial.direct t
def remainsOn : Debt := ⟨paper late,t,100,late.due,.yes⟩
def z : Option Offset.Bal := some ⟨93,4,0,7⟩
def after (a : Debt) := decideAt .quoted late [] t (.earlierDebt a)
theorem night :
    result .quoted late t=z ∧ now late=false ∧
    decideAt .quoted good [] t .lapse=z ∧ decideAt .quoted late [] t .lapse=none ∧
    after remainsOn=z ∧ after {remainsOn with existsAt:=.unknown}=none ∧
    after {remainsOn with existsAt:=.no}=none ∧
    after {remainsOn with day:=⟨20,5⟩}=none ∧
    after {remainsOn with document:=paper origin}=none ∧
    after {remainsOn with passive:=99}=none ∧
    decideAt .quoted late [] ⟨20,6⟩ (.earlierDebt remainsOn)=none := by
  repeat' first | apply And.intro | rfl

def ask := atEnd origin ⟨20,5⟩
def heard (n : Nat) := decideAt .explanation ask
  [⟨approve,{ask.pact with quantity:=n}⟩] t .lapse
theorem scope :
    heard 11=z ∧ heard 10=some ⟨100,11,0,0⟩ ∧
    heard 20=some ⟨100,11,0,0⟩ ∧
    decideAt .quoted ask [⟨approve,ask.pact⟩] t .lapse=some ⟨100,11,0,0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Autonomy.Counter.Day.Tests
