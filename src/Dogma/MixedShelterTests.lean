import Dogma.MixedShelter
import Dogma.MixedPowersTests
import Dogma.PlaceRules
set_option autoImplicit false
set_option maxHeartbeats 7600000
namespace Dogma.Redress.Shared.Division.Weather.Tests
open Fault.Trials (day)
open Division.Tests (ordinary)
open Shared.Trials (context faultOnly)
def subject := {ordinary.breach.debt with object:=.thing 91,units:=10}
def file := {ordinary with breach:=⟨subject,day 4,.defective⟩}
def venue := {Venue.delivered with claim:=subject,pointers:={written:={Standard.nowhere with contract:=some 7}}}
def goods : Item Delivery := ⟨71,4,day 4,⟨7,2,3,.thing 91,10⟩⟩
def seen : Seen := ⟨71,8,3,⟨4,1⟩⟩
def roomPlan : Storage := ⟨8,3,day 4,day 6,4,day 5,⟨5,1⟩,true,3⟩
def x : Case := ⟨file,venue,91,7,8,[(3,7),(3,8)],goods,day 6,4,5,1,8,true,
  some seen,roomPlan,true,.yes,day 7,day 8⟩
def assess (a : Case) (n:=15) (r:=Opportunity.Measure.limited) (v:=context)
    (ys : Money.Payments := []) :=
  (claim v r a n (day 9) ys).map fun p => p.2.2
def less := [Figures.mk 15 5 0]
def same := [Figures.mk 0 20 0]
def notice (u : Seen) := assess {x with notice:=some u}
def storage (s : Storage) := assess {x with plan:=s}
def pay : Item Delivery := ⟨75,4,day 9,⟨8,2,3,.money 1,7⟩⟩

theorem spoiled :
    route x=true ∧ room x=true ∧ (loss x).units=20 ∧ (matter x).preventable=15 ∧
    assess x=less ∧ assess x 0=same ∧ assess x 16=[] ∧
    assess x 16 .discretion=[⟨16,4,0⟩] ∧
    assess {x with ignored:=.no}=less ∧ assess {x with ignored:=.no} 15 .limited faultOnly=[] ∧
    assess {x with reasonable:=false}=[] ∧ assess {x with linked:=false} 0=[] ∧
    assess {x with spoiled:=10} 0=[] ∧ assess {x with badWeather:=day 4} 0=[] ∧
    assess {x with actual:=7} 0=[] ∧ assess {x with owns:=[(3,7),(2,8)]} 0=[] ∧
    assess {x with venue:={venue with pointers:={}}} 0=[] ∧
    assess {x with shipment:={goods with what:={goods.what with giver:=22}}} 0=[] ∧
    assess {x with shipment:={goods with what:={goods.what with recipient:=32}}} 0=[] := by
  repeat' first | apply And.intro | rfl

theorem knowledge :
    assess {x with notice:=none}=[] ∧ assess {x with notice:=none} 0=same ∧
    notice {seen with learned:=day 5}=less ∧ notice {seen with learned:=⟨5,1⟩}=[] ∧
    notice {seen with learned:=day 3}=[] ∧ notice {seen with load:=70}=[] ∧
    notice {seen with buyer:=4}=[] ∧ notice {seen with warehouse:=7}=[] ∧
    storage {roomPlan with freeFrom:=day 5}=less ∧
    storage {roomPlan with freeFrom:=⟨5,1⟩}=[] ∧
    storage {roomPlan with freeUntil:=day 5}=[] ∧ storage {roomPlan with finish:=day 6}=[] ∧
    storage {roomPlan with warehouse:=7}=[] ∧ storage {roomPlan with buyer:=2}=[] ∧
    storage {roomPlan with possible:=false}=[] ∧ storage {roomPlan with capacity:=2}=[] ∧
    storage {roomPlan with capacity:=3}=less := by
  repeat' first | apply And.intro | rfl

theorem paid :
    assess x 15 .limited context [pay]=[⟨15,0,2⟩] ∧
    assess x 15 .limited context [{pay with uid:=71}]=[] ∧
    assess x 15 .limited context [{pay with time:=day 6}]=[] ∧
    assess x 15 .limited context [{pay with uid:=71,time:=day 10}]=less ∧
    assess x 15 .limited context [{pay with what:={pay.what with giver:=5}}]=less := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Weather.Tests
