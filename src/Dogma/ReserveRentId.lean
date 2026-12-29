import Dogma.ReserveRentTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7600000
namespace Dogma.Reserve.Prospect.Trial
open Forfeit.Law.File (Page debts coherent)
open Forfeit.Writing.Trials (office)
def more (deal key : Key) : Page :=
  let y := moved 1
  let b := y.calendar.debt
  let other := {b with deal:=deal,key:=key,object:=.thing 7}
  let w := {office with subject:=[(b,.delay),(other,.quality)]}
  {y with papers:={y.papers with draft:=some w}}
def linked (deal key : Key) (r := Reading.automatic) :=
  Rent.list sent (more deal key) r .independent ⟨7,1⟩
theorem separate :
    coherent (more 4 8)=true ∧ Rent.fresh sent (more 4 8)=false ∧
    linked 4 8=[] ∧ linked 4 8 .exercise=[] ∧
    linked 4 7=[] ∧ linked 5 8=[(5,5,0,5)] ∧ linked 4 81=[(5,5,0,5)] ∧
    linked 4 81 .exercise=[(5,5,0,5)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.Prospect.Trial
