import Dogma.MilestoneLegacy
import Dogma.CessionTrials
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
namespace Dogma.Mercy.Milestones.Tests

def loan := (Cession.Trials.claim 90).b
def terms (n : Nat) : Pact := ⟨40,17,7,3,2,true,true,⟨5,0⟩,n,⟨false,true,true⟩,true⟩
def coin (n pos : Nat) (key:=7) : Item Delivery := ⟨50+pos,17,⟨5,pos⟩,⟨key,2,3,.money 1,n⟩⟩
def file (n : Nat) (xs : List (Item Delivery)) : Part.File :=
  ⟨loan,terms n,⟨5,3⟩,[],xs,.yes⟩
def cut : Moment := ⟨6,0⟩
def input (xs : List (Item Delivery)) := contract (file 30 xs) 40
def run (xs : List (Item Delivery)) := account (input xs) cut
def original := file 30 [coin 40 3]

theorem residual :
    Part.assess original cut=some (none,⟨0,40,50,0⟩) ∧
    account (contract original 60) cut=some (none,⟨0,40,50,0⟩) ∧
    account (contract original 40) cut=some (some ⟨5,3⟩,⟨30,40,20,0⟩) ∧
    run [coin 39 1,coin 1 3]=some (some ⟨5,3⟩,⟨30,40,20,0⟩) ∧
    run [coin 39 1,coin 1 4]=some (none,⟨0,40,50,0⟩) ∧
    run [coin 40 1,coin 5 2]=some (some ⟨5,1⟩,⟨30,45,15,0⟩) ∧
    run [coin 40 1,coin 21 2]=some (some ⟨5,1⟩,⟨30,60,0,1⟩) ∧
    run [coin 80 1]=some (some ⟨5,1⟩,⟨10,80,0,0⟩) ∧
    run [coin 40 1,coin 40 2]=some (some ⟨5,1⟩,⟨30,60,0,20⟩) ∧
    account (contract (file 90 []) 0) cut=some (some ⟨5,0⟩,⟨90,0,0,0⟩) ∧
    account (contract (file 30 []) 0) cut=some (some ⟨5,0⟩,⟨30,0,60,0⟩) := by
  repeat' first | apply And.intro | rfl

def agreed := input [coin 40 2]
def outsider : Interest := ⟨3,9,40,true,true⟩
theorem exclusions :
    account {agreed with accepted:={agreed.accepted with threshold:=39}} cut=
      some (none,⟨0,40,50,0⟩) ∧
    account {agreed with accepted:={agreed.accepted with agreement:=terms 29}} cut=
      some (none,⟨0,40,50,0⟩) ∧
    account {agreed with accepted:={agreed.accepted with deadline:=⟨5,4⟩}} cut=
      some (none,⟨0,40,50,0⟩) ∧
    account {agreed with rights:=[outsider]} cut=some (none,⟨0,40,50,0⟩) ∧
    account {agreed with complete:=.unknown} cut=none ∧
    run [coin 40 1 8]=none ∧ run [coin 40 1,coin 40 1]=none ∧
    run [{coin 40 1 with what:={(coin 40 1).what with recipient:=9}}]=none ∧
    account agreed ⟨5,1⟩=some (none,⟨0,0,90,0⟩) ∧
    account agreed ⟨5,2⟩=some (some ⟨5,2⟩,⟨30,40,20,0⟩) := by
  repeat' first | apply And.intro | rfl

def stamp : Confirmation := ⟨91,8,7,40⟩
def certificate (pos : Nat) (proof:=Evidence.yes) (a:=stamp) : Item Action :=
  ⟨300+pos,17,⟨5,pos⟩,.event a proof⟩
def both (xs : List (Item Action)) : Book :=
  let r := {agreed.proposed with extra:=[stamp]}
  ⟨r,r,[],xs,.yes⟩
def total (xs : List (Item Action)) := account (both xs) cut

theorem twoSteps :
    total [lift (coin 40 1),certificate 3]=some (some ⟨5,3⟩,⟨30,40,20,0⟩) ∧
    total [certificate 1,lift (coin 40 2)]=some (some ⟨5,2⟩,⟨30,40,20,0⟩) ∧
    total [lift (coin 40 1),certificate 4]=some (none,⟨0,40,50,0⟩) ∧
    total [lift (coin 40 1),certificate 2 .yes {stamp with issuer:=9}]=some (none,⟨0,40,50,0⟩) ∧
    total [lift (coin 40 1),certificate 2 .yes {stamp with pact:=41}]=none ∧
    total [lift (coin 40 1),certificate 2 .no]=some (none,⟨0,40,50,0⟩) ∧
    total [lift (coin 40 1),certificate 2 .no,certificate 3]=some (some ⟨5,3⟩,⟨30,40,20,0⟩) ∧
    total [lift (coin 40 1),certificate 2 .unknown]=none ∧
    total [lift (coin 40 1),certificate 2 .conflict]=none ∧
    total [lift (coin 40 1),certificate 1]=none ∧
    total [lift (coin 40 1),certificate 2,certificate 3]=some (some ⟨5,2⟩,⟨30,40,20,0⟩) ∧
    account (both [lift (coin 40 1),certificate 2 .unknown]) ⟨5,1⟩=some (none,⟨0,40,50,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Mercy.Milestones.Tests
