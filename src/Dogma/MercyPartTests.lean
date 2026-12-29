import Dogma.MercyPart
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 21000
namespace Dogma.Mercy.Part.Tests
open Mercy.Trials (loan offer pay outsider cut)
def pact : Pact := {offer with key:=7,remission:=30}
def file (xs : List (Item Delivery)) : File := ⟨loan,pact,⟨1,3⟩,[],xs,.yes⟩
def trial (xs : List (Item Delivery)) := assess (file xs) cut
def pair := [pay 40 1,pay 30 3]
def quick := file [pay 70 1]

theorem twoPayments :
    trial pair=some (some ⟨1,3⟩,⟨30,70,0,0⟩) ∧
    trial [pay 40 1,pay 30 4]=some (none,⟨0,70,30,0⟩) ∧
    trial [pay 69 1]=some (none,⟨0,69,31,0⟩) ∧
    trial [pay 85 1]=some (some ⟨1,1⟩,⟨15,85,0,0⟩) ∧
    trial [pay 70 1,pay 15 2]=some (some ⟨1,1⟩,⟨30,70,0,15⟩) ∧
    trial [pay 100 1]=some (some ⟨1,1⟩,⟨0,100,0,0⟩) ∧
    trial [pay 103 1]=some (some ⟨1,1⟩,⟨0,100,0,3⟩) ∧
    trial [pay 70 4]=some (none,⟨0,70,30,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem direct :
    trial [pay 70 0]=none ∧ trial [pay 40 1,pay 30 1]=none ∧
    trial [pay 40 1,{pay 30 2 with uid:=11}]=none ∧
    trial [{pay 70 1 with uid:=1}]=none ∧
    trial [{pay 70 1 with what:={(pay 70 1).what with recipient:=6}}]=none ∧
    trial [{pay 70 1 with what:={(pay 70 1).what with forKey:=8}}]=none ∧
    assess {quick with full:=.unknown} cut=none ∧
    assess {quick with rights:=[outsider]} cut=some (none,⟨0,70,30,0⟩) ∧
    assess {quick with rights:=[{outsider with decision:=9}]} cut=
      some (some ⟨1,1⟩,⟨30,70,0,0⟩) ∧
    assess {quick with offer:={pact with debtorYes:=false}} cut=some (none,⟨0,70,30,0⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Mercy.Part.Tests
