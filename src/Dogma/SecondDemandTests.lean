import Dogma.SecondDemand
import Dogma.MeansQuestionTests
set_option autoImplicit false
set_option maxHeartbeats 9500000
namespace Dogma.Secondary.Means.Instant.Presentation
open Dogma.Secondary.Trials Test

def send (n : Nat) : Demand := ⟨8,17,cut,⟨1,3,7,3,1,n⟩⟩
def inspect (q : Demand) (a := item 0 noOther 80) := examine {} a q
def askFor (n : Nat) (a : Docket) := inspect (send n) a

theorem addressee :
    let d := send 80
    inspect d = some .yes ∧ inspect (send 81) = some .no ∧ inspect (send 0) = none ∧
    inspect {d with what:={d.what with sender:=2}} = none ∧
    inspect {d with what:={d.what with against:=2}} = none ∧
    inspect {d with what:={d.what with against:=4}} = none ∧
    inspect {d with what:={d.what with debt:=8}} = none ∧
    inspect {d with what:={d.what with currency:=2}} = none ∧
    inspect {d with what:={d.what with principalCall:=4}} = none ∧
    inspect {d with deal:=18} = none ∧ inspect {d with uid:=3} = none ∧
    inspect {d with uid:=5} = none ∧ inspect {d with time:=call.time} = none ∧
    inspect d {item 0 noOther with relation:={basic 100 with opened:=⟨3,2⟩}} = none ∧
    inspect d {item 0 noOther with relation:={basic 100 with basis:=.benefit}} = none := by
  repeat' first | apply And.intro | rfl

theorem groundsAndLimits :
    askFor 1 (item 100 noOther) = some .no ∧
    askFor 1 (item 0) = some .no ∧
    askFor 40 (moved 60) = some .yes ∧ askFor 41 (moved 60) = some .no ∧
    askFor 1 (noAnswer cut) = some .no ∧ askFor 100 (noAnswer ⟨6,4⟩) = some .yes ∧
    askFor 1 {item 0 noOther with history:=⟨call,some (reply 0 (some last))⟩} = some .no ∧
    askFor 100 {item 0 noOther with history:=⟨call,some (reply 0 (some ⟨6,1⟩))⟩} = some .yes ∧
    askFor 1 {item 0 noOther with history:=⟨call,some (reply 100 (some cut))⟩} = none ∧
    askFor 1 {item 0 noOther with entries:=[paid false 20]} = none ∧
    askFor 1 (item 0 {noOther with right:=.unknown}) = some .unknown ∧
    askFor 1 (item 0 {noOther with right:=.conflict}) = some .conflict ∧
    askFor 61 {item 0 noOther with relation:={basic 100 with bound:=60}} = some .no := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Means.Instant.Presentation
