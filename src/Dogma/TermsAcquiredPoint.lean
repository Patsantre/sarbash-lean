import Dogma.TermsAcquiredPresent
import Dogma.TermsAcquiredTests
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace Dogma.Cession.TermsAcquired.Tests

def current (f : Case) (q : Nat) (t := due) (code := 42) (byWho := 6) :=
  (Again.exerciseNow f rows common none (site code) t
    {demand with byWhom:=byWho,quantity:=q}).map fun (u,b) =>
    (u.current.b.units,u.toHolder,u.toOthers,u.ineffective,b)
def small (q : Nat) (receiver := 6) (atTime : Moment := ⟨8,0⟩) :=
  {finalCash with time:=atTime,what:={finalCash.what with recipient:=receiver,units:=q}}
def withOne (e : Item Delivery) := {estate with payments:=[payment,e]}

theorem spent :
    current estate 70=some (70,30,0,0,true) ∧
    current further 70=some (0,100,0,0,false) ∧
    current further 0=some (0,100,0,0,false) ∧
    current (withOne (small 69)) 1=some (1,99,0,0,true) ∧
    current (withOne (small 69)) 70=some (1,99,0,0,false) ∧
    current (withOne (small 69)) 1 due 41=some (1,99,0,0,false) ∧
    current (withOne (small 69)) 1 due 42 3=some (1,99,0,0,false) ∧
    current (withOne (small 71)) 1=some (0,100,0,1,false) := by
  repeat' first | apply And.intro | rfl



theorem addressed :
    current (withOne (small 69 3)) 1=some (1,30,69,0,true) ∧
    current (withOne (small 69 7)) 70=some (70,30,0,69,true) ∧
    current (withOne {finalCash with what:={finalCash.what with forKey:=18}}) 70
       =some (70,30,0,70,true) ∧
    current (withOne {finalCash with uid:=31}) 70=none ∧
    current (withOne (small 70 6 later)) 70=some (70,30,0,0,true) ∧
    current (withOne (small 70 6 due)) 70=some (0,100,0,0,false) ∧
    current (withOne (small 70 6 due)) 70 ⟨8,0⟩=some (70,30,0,0,false) ∧
    current (withOne (small 70 6 later)) 70 later=some (0,100,0,0,false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TermsAcquired.Tests
