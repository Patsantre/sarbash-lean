import Dogma.CommonAgent
import Dogma.CommonInstallmentTests
set_option autoImplicit false
namespace Dogma.CommonFrame.Installment.Agent.Tests
open Trial (ask bond places)
open Paper (pair)
def point : Moment := ⟨8,1⟩
def later : Moment := ⟨8,2⟩
def term (t : Moment) := Recipient.Capacity.period ⟨7,0⟩ t
def hand (n : Nat) (r:=7) (atPlace:=3) (got:=true) (debt:=9) : Quality.Event :=
  ⟨⟨81,14,point,⟨debt,2,r,.money 1,n⟩⟩,atPlace,got⟩
def tryAt (e : Quality.Event) (m:=term later) (u:=Recipient.Reading.author)
    (c:=point) (byCreditor:=6) :=
  enter (pair (bond .agreement)) ask [⟨7,byCreditor,9,14,m⟩] u
    .together places ⟨⟨7,0⟩,point⟩ c e

theorem received :
    tryAt (hand 25)=some ⟨7,true,true,⟨point,3,true,.yes,true,25,75⟩⟩ ∧
    tryAt (hand 100)=some ⟨7,true,true,⟨point,3,true,.yes,true,100,0⟩⟩ ∧
    tryAt (hand 25 7 4)=some ⟨7,true,true,⟨point,4,true,.no,true,25,75⟩⟩ ∧
    tryAt (hand 25 7 3 false)=some ⟨7,true,true,⟨point,3,true,.yes,false,25,100⟩⟩ ∧
    tryAt (hand 25 7 3 true 10)=none ∧
    tryAt (hand 25) (term later) .author ⟨8,0⟩=none ∧
    tryAt (hand 25 6) .forged=some ⟨6,true,true,⟨point,3,true,.yes,true,25,75⟩⟩ := by
  repeat' first | apply And.intro | rfl

theorem limits :
    tryAt (hand 25) (term point)=some ⟨7,false,false,⟨point,3,true,.yes,true,25,100⟩⟩ ∧
    tryAt (hand 25) (term later) .author point 8=tryAt (hand 25) (term point) ∧
    tryAt (hand 25 8)=some ⟨8,false,false,⟨point,3,true,.yes,true,25,100⟩⟩ ∧
    tryAt (hand 25) (.revoked false false false) .author=
      some ⟨7,false,true,⟨point,3,true,.yes,true,25,75⟩⟩ ∧
    tryAt (hand 25) (.revoked false false false) .requireDisplay=
      tryAt (hand 25) (term point) ∧
    tryAt (hand 25) (.revoked true false true) .author=
      tryAt (hand 25) (term point) := by
  repeat' first | apply And.intro | rfl
end Dogma.CommonFrame.Installment.Agent.Tests
