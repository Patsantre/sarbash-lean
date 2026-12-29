import Dogma.TheftOnce
import Dogma.LateTheftTests
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 8400000
namespace Dogma.Impediment.Delay.Theft.Tests
open Redress.Delay
open Redress.Fault.Trials (day)
open Check (event old loss)
def reportAt (f : File) (v : Moment) := {f with breach:={f.breach with event:=v}}
def test (w : Moment) (f := culprit) (v := day 2) : Case :=
  let d := reportAt f v
  ⟨old,Check.calendar,d,{event 4 with when:=w},{proof with occurred:=w},day 8,
    ⟨d.breach,⟨0,1⟩,loss,day 8⟩,true⟩
def read (x : Case) (u := Onset.liable) :=
  (hear .tieRemains u x).map fun z => (z.risk,z.forDelay.isSome,z.forTheft.isSome,z.total)
def adjacent := test ⟨2,1⟩
def charge := some (true,true,true,40)
def free := some (false,false,false,0)
def change (a b : Bool) :=
  {adjacent with price:={adjacent.price with damage:={loss with linked:=a}},theftCaused:=b}

theorem minute :
    read (test (day 1))=free ∧ read (test (day 2))=free ∧
    read adjacent=charge ∧ read (test (day 3))=charge ∧
    read (test (day 3) culprit ⟨2,1⟩)=none ∧
    read (test (day 3) culprit (day 3))=none ∧
    read (test (day 4))=charge ∧ read (test (day 6))=none ∧
    (Edge.calculate adjacent.calendar ⟨0,1⟩ adjacent.failure adjacent.atCut
      adjacent.price).map Bond.units=some 40 ∧
    read (test ⟨2,1⟩ careful)=free ∧
    read (test ⟨2,1⟩ careful) .late=some (true,false,true,40) := by
  repeat' first | apply And.intro | rfl

theorem connections :
    read (change true true)=charge ∧
    read (change true false)=some (true,true,false,40) ∧
    read (change false true)=some (true,false,true,40) ∧
    read (change false false)=some (true,false,false,0) ∧
    read {adjacent with price:={adjacent.price with damage:={loss with victim:=99}}}=none ∧
    read {adjacent with price:={adjacent.price with damage:={loss with atTime:=day 2}}}=none ∧
    read {adjacent with price:={adjacent.price with shown:=day 7}}=none ∧
    read {adjacent with calendar:=barrier 2}=free ∧
    read {test (day 4) with calendar:=barrier 4}=some (false,true,false,40) ∧
    read {test (day 4) with calendar:={Check.calendar with
      barriers:=[⟨Check.calendar.debt,⟨0,1⟩,day 3,⟨3,1⟩,true,false⟩]}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Delay.Theft.Tests
