import Dogma.SoloGrantTitle

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Dogma.SoloGrant.Tests
def solo : Bond := ⟨61,77,101,.agreement,11,22,.doAct,.thing 33,1⟩
def voices : Origin.Assembly := ⟨11,22,[],6,[⟨11,6⟩,⟨22,6⟩]⟩
def note (r : Clause) : Record := ⟨solo,r,6⟩
def proposal : Presentation := ⟨⟨102,77,⟨3,2⟩,⟨61,11,22,.thing 33,1⟩⟩,false⟩
def receipt : Presentation := ⟨⟨103,77,⟨3,3⟩,⟨61,11,22,.thing 33,1⟩⟩,true⟩
def grant (r : Clause) (i : Nat) : Case :=
  ⟨note r,[note r],voices,⟨3,1⟩,11,[proposal,receipt],⟨3,i⟩,true⟩
def usual := grant .ownership 3

theorem onePromise :
    creates usual solo=true ∧ inspect (grant .ownership 0) 33=none ∧
    inspect (grant .ownership 1) 33=some ⟨solo,0,true,11⟩ ∧
    inspect (grant .ownership 2) 33=some ⟨solo,0,true,11⟩ ∧
    inspect usual 33=some ⟨solo,1,false,22⟩ ∧
    (∀ b, creates usual b=true → b=solo) ∧
    (∀ b, creates usual b=true → ∀ k, b.object ≠ .money k) := by
  have a := (grant_iff usual 33).mp (by rfl)
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun b h => (sole a b).mp h,?_⟩
  intro b h k
  rw [(sole a b).mp h]
  exact fun e => Object.noConfusion e

theorem terms :
    inspect (grant .atAgreement 1) 33=some ⟨solo,0,true,22⟩ ∧
    inspect (grant .use 3) 33=some ⟨solo,1,false,11⟩ ∧
    inspect {usual with file:=[note .use]} 33=none ∧
    inspect {usual with file:=[note .use,note .ownership]} 33=none ∧
    inspect {usual with owner:=22} 33=none ∧
    inspect {usual with parties:=⟨11,22,[],6,[⟨11,6⟩]⟩} 33=none ∧
    inspect {usual with parties:=⟨11,22,[],6,[⟨22,6⟩]⟩} 33=none := by
  repeat' first | apply And.intro | rfl

def more (u i : Nat) :=
  {receipt with event:={receipt.event with uid:=u,time:=⟨3,i⟩}}

theorem controls :
    inspect {usual with complete:=false} 33=none ∧
    inspect {usual with items:=[more 104 1]} 33=none ∧
    inspect {usual with items:=[more 104 2,receipt]} 33=none ∧
    inspect {usual with items:=[proposal,more 102 3]} 33=none ∧
    inspect {usual with items:=[proposal,receipt,more 104 4]} 33=inspect usual 33 ∧
    inspect {usual with items:=[{receipt with event:={receipt.event with what:=
      {receipt.event.what with object:=.thing 34}}}]} 33=none ∧
    inspect {usual with items:=[{receipt with event:={receipt.event with what:=
      {receipt.event.what with recipient:=23}}}]} 33=none := by
  repeat' first | apply And.intro | rfl

end Dogma.SoloGrant.Tests
