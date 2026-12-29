import Dogma.MixedSubstitute
import Dogma.MixedPowersTests
import Dogma.ReplaceTrials
set_option autoImplicit false
set_option maxHeartbeats 7400000
namespace Dogma.Redress.Shared.Division.Prices.Tests
open Fault.Trials (day)
open Division.Tests (ordinary)
open Shared.Trials (context faultOnly)
open Injury.Replace (NewDeal Contract run)
def subject := {ordinary.breach.debt with object:=.thing 91,units:=1}
def breach : Incident := ⟨subject,day 4,.missing⟩
def file := {ordinary with breach:=breach}
def notice : Warning := ⟨subject,2,3,day 4,day 1,some (day 2)⟩
def early : Offer := ⟨subject,14,1,.thing 91,1,125,day 5,true⟩
def actual : NewDeal :=
  ⟨3,12,16,7,4,.thing 91,.thing 91,day 9,day 10,.yes,.yes,1,1,150⟩
def x : Case := ⟨91,100,day 0,file,actual,notice,early,3,8,true,.yes,day 11,day 12⟩

def assess (a : Case) (n : Nat) (r:=Opportunity.Measure.limited) (v:=context) :=
  (claim v r a n (day 12) []).map (fun p => p.2.2)
def less := [Figures.mk 25 25 0]
def same := [Figures.mk 0 50 0]
def put (d : Option Moment) := {x with warning:={notice with delivered:=d}}
def pay : Item Delivery := ⟨28,4,day 10,⟨8,2,3,.money 1,7⟩⟩
theorem prices :
    gross x=50 ∧ earlier x=25 ∧ avoidable x=25 ∧
    assess x 0=same ∧ assess x 25=less ∧ assess x 26=[] ∧
    assess x 26 .discretion=[⟨26,24,0⟩] ∧ assess x 51 .discretion=[] ∧
    (claim context .limited x 25 (day 12) [pay]).map (fun p => p.2.2)=[⟨25,18,0⟩] ∧
    assess {x with skippedWithFault:=.no} 25 .limited faultOnly=[] ∧
    assess {x with skippedWithFault:=.no} 25=less ∧
    assess {x with reasonable:=false} 25=[] ∧
    assess {x with days:=7} 25=[] ∧ assess {x with days:=6} 25=less ∧
    assess {x with days:=2} 25=[] ∧
    assess (put (some ⟨3,9⟩)) 25=less ∧ assess (put (some (day 4))) 25=[] ∧
    assess (put none) 25=[] ∧ assess (put none) 0=same ∧
    assess (put (some (day 0))) 25=[] ∧
    assess {x with warning:={notice with author:=9}} 25=[] ∧
    assess {x with warning:={notice with customer:=8}} 25=[] := by
  repeat' first | apply And.intro | rfl

def usingOffer (o : Offer) := assess {x with opportunity:=o} 25
theorem comparisons :
    usingOffer {early with dated:=⟨5,1⟩}=[] ∧
    usingOffer {early with available:=false}=[] ∧
    usingOffer {early with about:={subject with deal:=18}}=[] ∧
    usingOffer {early with seller:=2}=[] ∧ usingOffer {early with seller:=3}=[] ∧
    usingOffer {early with currency:=2}=[] ∧ usingOffer {early with product:=.thing 92}=[] ∧
    usingOffer {early with qty:=2}=[] ∧ usingOffer {early with price:=126}=[] ∧
    usingOffer {early with price:=124}=less ∧
    avoidable {x with opportunity:={early with price:=85}}=50 ∧
    assess {x with receipt:={actual with qty:=2}} 0=[] ∧
    assess {x with receipt:={actual with replaces:=.unknown}} 0=[] ∧
    assess {x with receipt:={actual with product:=.thing 92}} 0=[] ∧
    assess {x with receipt:={actual with known:=day 12}} 25=[] := by
  repeat' first | apply And.intro | rfl

def contract : Contract :=
  ⟨subject,{Venue.delivered with claim:=subject,born:=day 0},day 5,day 6,true,some (day 4),.yes,1,100⟩
theorem stop :
    Also x contract ∧
    run request contract (day 11) (day 12) (.agreed actual) [] none=[⟨1,0,0,50,none⟩] ∧
    run request {contract with early:=false} (day 11) (day 12) (.agreed actual) [] none=[] ∧
    assess x 25=less := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,rfl⟩,rfl,rfl,rfl⟩
end Dogma.Redress.Shared.Division.Prices.Tests
