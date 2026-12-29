import Dogma.OffsetExchangeTrial
import Dogma.OffsetExchangeTests
set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6400000
namespace Dogma.Offset.Register.Exchange.Same.Check
open Trials

def small : Hearing.File :=
  let f := app false
  {f with d:={f.d with notice:={f.d.notice with what:={f.d.notice.what with amount:=1}}}}

def change (both : Bool) : Registry :=
  let r := file false
  {r with
    acts:=if both then fun i => if i=43 then some small else none else r.acts
    copies:=fun i => if i=99 then some ⟨43,small.d.notice.what⟩ else none}

def summary (r:=file false) (first:=x) (other:=y) (cut:=Moment.mk 3 3) :=
  (trial r {} receipt 43 first other cut).map fun a =>
    (a.1.money 10,a.1.money 20,a.2.offset 10,a.2.offset 20,left r a.1 10,left r a.2 10)
def reduced (z : Item Delivery) := {z with what:={z.what with units:=1}}
theorem exactText :
    summary=some (100,100,100,100,some 0,some 0) ∧
    summary (change false)=none ∧ summary (change true)=none ∧
    summary (change false) (reduced x) (reduced y)=none ∧
    summary (change true) (reduced x) (reduced y)=some (1,1,1,1,some 99,some 99) ∧
    summary (file true)=none := by
  repeat' first | apply And.intro | rfl

theorem ordered :
    summary (file false) x {y with uid:=31}=none ∧
    summary (file false) x {y with uid:=30}=none ∧
    summary (file false) x {y with time:=⟨3,2⟩}=none ∧
    summary (file false) {x with time:=⟨3,4⟩} y ⟨3,5⟩=none ∧
    summary (file false) x y ⟨3,2⟩=none ∧
    summary (file false) x {y with what:={y.what with units:=99}}=none ∧
    summary (file false) x {y with what:={y.what with object:=.money 8}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Exchange.Same.Check
