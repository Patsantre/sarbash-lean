import Dogma.EndByCause
import Dogma.StayCircuitTests
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Personal.End.Other.Tests
open Stop.Circuit.Tests (linked applyNow letter)
def t : Moment := ⟨3,2⟩
def b := applyNow.active.b
def q : Bond := ⟨7,100,1,2,⟨1,0⟩,⟨5,0⟩,⟨2,0⟩,40⟩
def suit : Demand := ⟨7,100,1,2,⟨3,1⟩,.court,0,40⟩
def report (e : Document) (r:=q) := remaining b r t e {} [suit]
def pardon : Mercy.Pact := ⟨90,11,7,1,0,true,true,t,70,⟨false,true,false⟩,true⟩
def replacement : Substitute.Episode :=
  ⟨⟨90,7,0,1,⟨3,1⟩,true,.substitute,.thing 99,1,false⟩,90,⟨4,11,t,⟨7,0,1,.thing 99,1⟩⟩,true,none⟩

theorem sameDay :
    addressed q suit=true ∧ timely {} t suit=true ∧
    report (.setoff applyNow)=some 0 ∧ report (.setoff Stop.Circuit.Tests.linked)=none ∧
    report (.setoff (Stop.Circuit.Tests.letter t 1 69).loans)=none ∧
    report (.setoff applyNow) {q with closes:=⟨3,1⟩}=none ∧
    report (.setoff applyNow) {q with debt:=8}=none ∧
    report (.instead replacement)=some 0 ∧
    report (.instead {replacement with reached:=false})=none ∧
    report (.instead {replacement with forAgreement:=91})=none ∧
    report (.pardon pardon [])=some 0 ∧
    report (.pardon {pardon with remission:=69} [])=none ∧
    report (.pardon {pardon with debtorYes:=false} [])=none ∧
    report (.pardon pardon [⟨1,4,90,true,true⟩])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.End.Other.Tests
