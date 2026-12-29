import Dogma.WindupReach
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 18000
namespace Dogma.Windup.Security.Reach.Check
open Windup.Tests (backing petition cut late enough)
open Windup.Order.Tests (yes)

def trial (xs : List Personal.End.Demand) (z:=backing) (v:=Personal.End.Reading.mk false false)
    (e:=Evidence.yes) := pair v z xs cut cut e
def part := petition 1
def full := {part with hi:=10}
def paid := {backing with book:=enough}
theorem estate :
    Order.ready yes=true ∧ enough∈yes.claims ∧ link paid=true ∧
    trial [part] paid=some (0,0) ∧ trial [part,full,part] paid=some (0,0) := by
  refine ⟨rfl,List.mem_cons_self ..,rfl,rfl,rfl⟩
theorem scope :
    trial []=some (0,0) ∧ trial [part]=some (5,7) ∧ trial [part,part]=some (5,7) ∧
    trial [part,full]=some (7,7) ∧ trial [late]=some (0,0) ∧
    trial [late] backing {letter:=true}=some (5,7) ∧
    trial [petition 2]=some (0,0) ∧ trial [petition 2] backing {concurrentFirst:=true}=some (5,7) ∧
    trial [petition 3]=some (0,0) ∧ trial [{part with target:=1}]=some (0,0) ∧
    trial [{part with hi:=3}]=some (0,0) ∧ trial [{part with lo:=10,hi:=13}]=some (0,0) ∧
    trial [full] backing {} .unknown=none ∧ trial [full] backing {} .no=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Security.Reach.Check
