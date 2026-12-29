import Dogma.ForfeitBindingTests
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 14000000
namespace Dogma.Forfeit.Law.File

theorem sameCalendar {x k} (ok : k ∈ menu x) (g : Redress.Delay.Span)
    (mem : g ∈ x.calendar.barriers) :
    (g.debt.deal=x.calendar.debt.deal → g.debt.key=x.calendar.debt.key →
      g.debt=x.calendar.debt) ∧ g.part.fits g.debt.units=true ∧ g.start.earlier g.finish=true := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,j,v⟩,_⟩ := (exactMenu ..).mp ok
  exact ⟨obstacle x g ((identified x).mpr j) mem,v g mem⟩

namespace Single
open Writing.Trials (sale)
open Forfeit.Trials (taxi money)
def stop (b : Bond) : Redress.Delay.Span := ⟨b,⟨0,1⟩,⟨3,0⟩,⟨5,0⟩,true,false⟩
def stopped (x : Page) (gs : List Redress.Delay.Span) : Page :=
  {x with calendar:={x.calendar with barriers:=gs}}

theorem otherRecord :
    coherent (stopped saleSheet [stop sale])=true ∧
    selected (stopped saleSheet [stop sale])=[] ∧
    coherent (stopped saleSheet [stop {sale with debtor:=99}])=false ∧
    selected (stopped saleSheet [stop {sale with debtor:=99}])=[] ∧
    selected (stopped saleSheet [stop {sale with deal:=5,debtor:=99}])=[[50000]] ∧
    selected (stopped saleSheet [stop {sale with deal:=5},stop {sale with deal:=5,debtor:=99}])=[] ∧
    selected (stopped saleSheet [{stop sale with finish:=⟨2,0⟩}])=[] ∧
    selected (stopped saleSheet [{stop sale with part:=⟨0,2⟩}])=[] ∧
    selected (stopped saleSheet [{stop sale with finish:=⟨4,0⟩}])=[[50000]] := by
  repeat' first | apply And.intro | rfl

theorem loanRecord :
    selected (stopped (invoice (taxi true)) [stop {money 1000 with debtor:=99}])=[] ∧
    selected (stopped (invoice (taxi true)) [stop {money 1000 with units:=999}])=[] ∧
    selected (stopped (invoice (taxi true)) [stop {money 1000 with deal:=5}])=[[100000]] := by
  repeat' first | apply And.intro | rfl
end Single
end Dogma.Forfeit.Law.File
