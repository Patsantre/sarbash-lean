import Dogma.PromisePaidTests
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 12000000
namespace Dogma.Personal.Routes.Choice.Identifier
open Choice.Tests (ask call answer)
open Settled.Tests (order due t)
open Transfer.Single (post)

def sheet (r a : Key) : Packet :=
  let w := {answer.what with toId:=r}
  {ask 10 with prior:=some ⟨{call with uid:=r},some {answer with uid:=a,what:=w}⟩,means:=some ⟨r,(ask 10).cut,70,⟨10,0,0⟩⟩}

def price (n : Key) : Item Tape.Action := ⟨n,11,t,.onMain ⟨7,0,1,.money 1,20⟩⟩
def suretyPayment (n : Key) := Transfer.Single.post {Settled.Tests.order 20 with uid:=n}
def run (x : Item Tape.Action) (k := ask 10) :=
  Path.purchaseCase purchase 41 k .uncovered .no t [x]

theorem keys :
    run (price 10)=some [⟨.regular,some 70,some ⟨⟨50,70⟩,0,0⟩⟩] ∧
    run (suretyPayment 10)=some [⟨.regular,some 70,some ⟨⟨50,50⟩,0,0⟩⟩] ∧ run (price 71)=none ∧ run (suretyPayment 71)=none ∧
    run (suretyPayment 3)=none ∧ run (price 5)=none ∧
    run (suretyPayment 10) (sheet 71 5)=none ∧ run (price 10) (sheet 3 71)=none ∧
    due (Settled.Tests.order 20) .yes (sheet 71 5)=none ∧ due (Settled.Tests.order 20) .yes (sheet 3 71)=none ∧
    due (Settled.Tests.order 20) .yes (sheet 3 3)=none ∧
    due (Settled.Tests.order 20) .yes (sheet 4 6)=some [(.statute,some 20,some (50,20,2))] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Routes.Choice.Identifier
