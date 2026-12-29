import Dogma.HomeContinuityRead
import Dogma.HelperBasisTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 19000
namespace Dogma.Foreign.HelperBasis.Continuity.Tests
open Actor PersonalOffer
def r : Frame := forDebtor (.money 1) 30 5 100
def start : Moment := ⟨5,1⟩
def next : Moment := ⟨5,2⟩
def home (ends : Option Moment) (e := Evidence.unknown) : Case :=
  ⟨r,⟨3,1⟩,r.principal,r.proposal,⟨20,10,30,81,81,17,true,⟨4,1⟩,ends⟩,e,false,[],false⟩
def unresolved := home none
def quiet : Journal := ⟨start,[]⟩
def receipt (c : Choice) : Item Response := ⟨12,17,next,⟨20,30,r.principal,8,c⟩⟩
def logged (c : Choice) : Journal := ⟨⟨5,3⟩,[receipt c]⟩
def keep (z : Report) := z.assessment == .excludesInStrictSense .keepHome
def required (z : Report) := z.mode == .required
def ok (a : Case) (ask : Report → Bool) (j := quiet) :=
  decideOn .examples a .enforced j ask
def waiting : Report := ⟨.excludesInStrictSense .keepHome,.required,none,none⟩
def bare : Report := ⟨.unaddressed,.required,none,none⟩

theorem split :
    caseOf (file unresolved none) .unknown = some unresolved ∧
    evaluate .examples (file unresolved none) .enforced quiet = some waiting ∧
    outcomes .examples unresolved .enforced quiet = [some bare,some waiting] ∧
    ok unresolved keep = some .unknown ∧ ok unresolved required = some .yes ∧
    ok (home (some start)) keep = some .no ∧ ok (home (some next)) keep = some .yes ∧
    ok (home none .yes) keep = some .yes ∧ ok (home none .no) keep = some .no ∧
    ok (home (some start) .yes) required = some .conflict ∧
    ok (home (some next) .no) keep = some .conflict := by
  repeat' first | apply And.intro | rfl

theorem action :
    ok unresolved (fun z => z.received.isNone) = some .yes ∧
    ok unresolved (fun z => z.received == some true) (logged .accept) = some .yes ∧
    ok unresolved (fun z => z.received == some false) (logged .decline) = some .yes ∧
    ok unresolved (fun z => keep z && z.received == some true) (logged .accept) = some .unknown ∧
    ok unresolved (fun z => keep z && !required z) = some .no ∧
    ok unresolved keep ⟨⟨5,3⟩,[receipt .accept,receipt .decline]⟩ = none ∧
    ok {unresolved with housing:={unresolved.housing with occupied:=82}} keep = some .no ∧
    ok {unresolved with housing:={unresolved.housing with longAt:=next}} keep = some .no ∧
    ok {unresolved with offer:={r.proposal with uid:=77}} keep = some .no := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.HelperBasis.Continuity.Tests
