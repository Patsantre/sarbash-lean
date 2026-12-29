import Dogma.MoveRepaidTests
import Dogma.TripExpense
set_option autoImplicit false
namespace Dogma.Venue.Increase.Travel.Tests
open Journey
open Journey.Tests (old newTrip truck cut)
open Increase.Tests (six four record endDay)

def deal := {Journey.Tests.empty with before:=setAddress Journey.Tests.empty.before 11,following:=setAddress Journey.Tests.empty.following 31}
def unagreed : Move :=
  let b := {Journey.Tests.empty.before.claim with basis:=.injury}
  {Journey.Tests.empty with before:={Journey.Tests.empty.before with claim:=b},following:={Journey.Tests.empty.following with claim:=b}}
def wrongBasis :=
  {truck with arrived:={truck.arrived with what:={truck.arrived.what with debt:=unagreed.before.claim}}}

theorem contract :
    agreedRoute deal=true ∧ fallbackRoute deal truck=false ∧
    assessed deal cut (extra 20 17) truck=some (some (10,20,17),some (10,77)) ∧
    assessed Journey.Tests.empty cut (extra 20 17) truck=assessed deal cut (extra 20 17) truck ∧
    arrival unagreed cut (extra 20 17) wrongBasis=true ∧
    assessed unagreed cut (extra 20 17) wrongBasis=none ∧
    assessed {deal with following:=setAddress Journey.Tests.empty.following 32} cut (extra 20 17) truck=none := by
  repeat' first | apply And.intro | rfl

def paper (x : Trip) : Record := ⟨record,x⟩
def attributedAt (x : Trip) := outstanding (paper x) endDay x []
def trip (i : Nat) (t : Moment) := {old with arrived:={old.arrived with uid:=i,time:=t}}

theorem identity :
    outstanding (paper old) endDay old [six]=some 4 ∧
    outstanding (paper old) endDay old [six,four]=some 0 ∧
    outstanding (paper old) endDay old [{six with uid:=42}]=none ∧
    outstanding (paper old) endDay newTrip []=none ∧
    outstanding (paper old) endDay (trip 43 ⟨9,0⟩) []=none ∧
    attributedAt (trip 53 ⟨10,5⟩)=none ∧
    attributedAt (trip 53 ⟨9,0⟩)=none ∧
    attributedAt (trip 42 ⟨9,1⟩)=none ∧
    attributedAt (trip 42 ⟨10,5⟩)=none ∧
    attributedAt (trip 42 ⟨9,0⟩)=some 10 := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Increase.Travel.Tests
