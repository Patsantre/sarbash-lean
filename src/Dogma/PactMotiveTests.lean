import Dogma.PactMotiveReward
import Dogma.PromiseAgreedTests

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
namespace Dogma.PactMotive.Tests
open Personal Personal.Promise Personal.Promise.Triangle
open Personal.Promise.Triangle.Tests (pact free q limited)
open Backing.Schedule.Tests (price)
open Receipts (View)

def cut : Moment := ⟨10,2⟩
def result18 : Bool × View := (false,⟨⟨82,18,0⟩,some (q 18)⟩)
def result17 : Bool × View := (false,⟨⟨82,18,0⟩,some (q 17)⟩)
def result30 : Bool × View := (false,⟨⟨50,50,0⟩,some (q 30)⟩)


theorem one :
    review (free 1) (price 42) cut = none ∧
    Agreed.examine (free 1) (price 42) cut = none ∧
    confirm (free 1) (price 42) cut = some (.stipulated 1 2 1) ∧
    examine (free 0) (price 42) cut = some ⟨.ordinary,none,none,result18⟩ ∧
    examine (free 1) (price 42) cut = some ⟨.stipulated 1 2 1,none,none,result18⟩ ∧
    examine (withFee (pact (some 17)) 1) (price 42) cut =
      some ⟨.stipulated 1 2 1,none,none,result17⟩ := by
  repeat' first | apply And.intro | rfl

theorem motives30 :
    examine {limited with motive := .request} (price 10) cut =
      some ⟨.ordinary,none,none,result30⟩ ∧
    examine {limited with motive := .family} (price 10) cut =
      some ⟨.ordinary,none,none,result30⟩ ∧
    examine {free 1 with motive := .request} (price 10) cut =
      some ⟨.stipulated 1 2 1,none,none,result30⟩ ∧
    examine {free 1 with motive := .family} (price 10) cut =
      some ⟨.stipulated 1 2 1,none,none,result30⟩ := by
  repeat' first | apply And.intro | rfl

def separate (recipient : Option Person) :=
  {pact (some 17) with side := some ⟨1,0,1,recipient⟩}

def fromThird (payer : Person) : Reward :=
  ⟨100,7,⟨4,29,⟨6,0⟩,⟨103,payer,2,.money 1,1⟩⟩⟩

theorem threeSources :
    examine (separate none) (price 42) cut =
      some ⟨.ordinary,some [0,1],none,result17⟩ ∧
    examine (separate (some 1)) (price 42) cut =
      some ⟨.ordinary,some [0],none,result17⟩ ∧
    examine (separate (some 2)) (price 42) cut =
      some ⟨.ordinary,some [1],none,result17⟩ ∧
    examine {separate (some 2) with side := some ⟨3,0,1,some 2⟩} (price 42) cut =
      some ⟨.ordinary,some [],none,result17⟩ ∧
    examine (separate (some 2)) (price 42) cut (some (fromThird 0)) =
      some ⟨.ordinary,some [1],some (fromThird 0),result17⟩ ∧
    examine limited (price 42) cut (some (fromThird 3)) =
      some ⟨.ordinary,none,some (fromThird 3),result18⟩ ∧
    examine (free 1) (price 42) cut (some (fromThird 3)) =
      some ⟨.stipulated 1 2 1,none,some (fromThird 3),result18⟩ := by
  repeat' first | apply And.intro | rfl

def detect (u : Reward) := (examine limited (price 42) cut (some u)).map Report.reward

theorem wrongReward :
    detect (fromThird 1) = some none ∧ detect (fromThird 2) = some none ∧
    detect {fromThird 3 with deed := 101} = some none ∧
    detect {fromThird 3 with principal := 8} = some none ∧
    detect {fromThird 3 with payment := {(fromThird 3).payment with uid := 2}} = some none ∧
    detect {fromThird 3 with payment := {(fromThird 3).payment with time := ⟨10,3⟩}} = some none ∧
    detect {fromThird 3 with payment := {(fromThird 3).payment with
      what := ⟨103,3,1,.money 1,1⟩}} = some none ∧
    detect {fromThird 3 with payment := {(fromThird 3).payment with
      what := ⟨7,3,2,.money 1,1⟩}} = some none := by
  repeat' first | apply And.intro | rfl

def mixed (a b : Nat) := {free a with giver := (free b).giver}
def atDate (d : Moment) := {free 1 with giver := {(free 1).giver with date := d}}



theorem counterexample :
    Agreed.examine (withFee (mixed 1 2) 0) (price 42) cut = some result18 ∧
    examine (mixed 1 2) (price 42) cut = none ∧
    examine (mixed 0 1) (price 42) cut = none ∧
    examine (mixed 1 0) (price 42) cut = none ∧
    examine {free 1 with giver := {(free 1).giver with who := 0},motive := .request}
      (price 42) cut = none ∧
    examine {free 1 with beneficiary := {(free 1).beneficiary with who := 2}}
      (price 42) cut = none ∧
    examine {free 1 with giver := (withFee (pact (some 31)) 1).giver}
      (price 42) cut = none ∧
    examine (free 1) {price 42 with goods := {(price 42).goods with source := 28}} cut = none ∧
    examine (free 1) {price 42 with buyerCopy := (price 42).sellerCopy} cut = none := by
  repeat' first | apply And.intro | rfl

theorem timing :
    confirm (free 1) (price 42) ⟨1,1⟩ = none ∧
    confirm (free 1) (price 42) ⟨1,2⟩ = some (.stipulated 1 2 1) ∧
    examine (free 1) (price 42) ⟨1,2⟩ = none ∧
    examine (atDate cut) (price 42) cut = some ⟨.stipulated 1 2 1,none,none,result18⟩ ∧
    examine (atDate ⟨10,3⟩) (price 42) cut = none ∧
    examine (free 1) (price 60) cut =
      some ⟨.stipulated 1 2 1,none,none,true,⟨100,0,0⟩,none⟩ ∧
    examine (free 1) (price 59) cut =
      some ⟨.stipulated 1 2 1,none,none,false,⟨99,1,0⟩,some (q 1)⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.PactMotive.Tests
