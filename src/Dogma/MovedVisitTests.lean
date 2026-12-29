import Dogma.MovedVisit
set_option autoImplicit false
namespace Dogma.Venue.Journey.Tests

def home : Move :=
  {freight with
    before:={freight.before with creditorHomeAtBirth:=.individual 7},
    following:={freight.following with creditorHomeAtBirth:=.individual 7}}
def empty : Move :=
  let g := goods false [] true
  {transport with before:=g,following:={g with debtorHome:=.individual 31}}
def old : Trip :=
  ⟨.deliver,⟨8,3⟩,some false,⟨42,17,⟨9,0⟩,⟨home.before.claim,10,20,7⟩⟩⟩
def newTrip : Trip :=
  {old with aware:=some true,arrived:={old.arrived with what:={old.arrived.what with site:=9}}}
def truck : Trip :=
  ⟨.collectEmpty,⟨8,3⟩,some true,⟨42,17,⟨9,0⟩,⟨empty.before.claim,20,10,31⟩⟩⟩
def cut : Moment := ⟨9,1⟩
def see (n : Option Moment) := assessed {home with notified:=n} cut (extra 10 10)

theorem homeVisit :
    see none old=some (some (20,10,10),some (20,77)) ∧
    see (some ⟨8,4⟩) old=see none old ∧ see (some ⟨8,2⟩) old=none ∧
    see (some ⟨8,2⟩) newTrip=see none old ∧
    see none {old with aware:=none}=none ∧
    see none {old with aware:=some true}=none ∧
    see none {old with purpose:=.collectEmpty}=none ∧
    see none {old with left:=⟨8,0⟩}=none ∧
    assessed home ⟨8,4⟩ (extra 10 10) old=none ∧
    see none {old with arrived:={old.arrived with what:={old.arrived.what with site:=8}}}=none := by
  repeat' first | apply And.intro | rfl

theorem collection :
    assessed empty cut (extra 20 10) truck=some (some (10,20,10),some (10,77)) ∧
    assessed empty cut (extra 20 0) truck=some (none,some (10,77)) ∧
    assessed empty cut {extra 20 10 with addedRisk:=false} truck=some (some (10,20,10),none) ∧
    assessed empty cut (extra 10 10) truck=none ∧
    assessed empty cut (extra 20 10) {truck with purpose:=.deliver}=none ∧
    assessed empty cut (extra 20 10) {truck with arrived:={truck.arrived with deal:=18}}=none ∧
    assessed empty cut (extra 20 10) {truck with arrived:={truck.arrived with
      what:={truck.arrived.what with who:=10,whom:=20}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Venue.Journey.Tests
