import Dogma.EstateCurrentTrials
import Dogma.EstatePrincipal
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Personal.Transfer.Inheritance.File.Principal.Check
open Collateral Mortal.Pool

open Inheritance.Trial Inheritance.File.Tests

def p (key giver n : Nat) (t : Moment) : Item Delivery :=
  ⟨key,11,t,⟨7,giver,1,.money 1,n⟩⟩
def debt (beforeDeath : Nat) (d : Data := base) :=
  {original (book 50) d with receipts:=
    if beforeDeath=0 then [] else [p 12 0 beforeDeath ⟨1,1⟩]}
def left (n : Nat) (spent := 0) (d : Data := base) (xs : List (Item Delivery) := []) :=
  primary (debt n d) {d.accepted with consumed:=spent} (book 50).cut d.known xs
def given (n : Nat) (id := 13) (who := 4) (t := Moment.mk 3 1) :=
  left 5 10 base [p id who n t]
def acceptedAt (d : Nat) :=
  let e := {base with accepted:={base.accepted with date:=⟨2,d⟩,known:=⟨2,3⟩}}
  ((pool (book 50) e ⟨4,0⟩).isSome,(report (book 50) e .analogy).isSome)

theorem separateLimits :
    left 0=some (50,40,0) ∧ left 5 10=some (45,30,0) ∧
    left 49 40=some (1,0,0) ∧ left 50=none ∧ left 51=none ∧ left 1 41=none ∧
    left 0 0 (tied true false)=some (50,40,0) ∧ left 0 0 tiedByDebtor=none ∧
    left 0 0 {base with accepted:={base.accepted with heir:=1}}=none ∧
    left 0 0 {base with accepted:={base.accepted with estate:=8}}=none ∧
    left 0 0 {base with accepted:={base.accepted with accepted:=false}}=none ∧
    left 0 0 {base with known:=⟨1,3⟩}=none := by
  repeat' first | apply And.intro | rfl

theorem earlierAndLater :
    given 25=some (20,5,0) ∧ given 30=some (15,0,0) ∧ given 31=some (14,0,1) ∧
    given 25 12=none ∧ given 25 13 0=none ∧ given 25 13 4 ⟨1,2⟩=none ∧
    given 25 13 4 ⟨1,3⟩=some (20,5,0) ∧
    acceptedAt 0=(true,true) ∧ acceptedAt 1=(true,true) ∧ acceptedAt 2=(false,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Inheritance.File.Principal.Check
