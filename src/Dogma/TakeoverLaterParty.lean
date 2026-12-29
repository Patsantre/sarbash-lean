import Dogma.TakeoverOrderTests
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.LaterParty
open Secondary.Means.Instant.Presentation (send)
open Takeover.Tests (simple baseCase a now accepts)
open Takeover.Return.Tests (paid cause letters)
open Secondary.Triangle.Opposition.Tests (charge old)
open Takeover.Order.Tests (law rule)
def add (p : Person) (k : Moment) (b:=a) :=
  {simple with signed:=⟨b,p,k⟩::simple.signed}

def request (x : Case) :=
  Order.question x (law []) {} baseCase (send 100) .yes
def returnTo (x : Case) :=
  Order.reply x (law []) .paid paid letters cause (charge paid 45) old
def response (x : Case) :=
  Return.ask x .paid paid letters cause (charge paid 45) old
def mid : Moment := ⟨3,2⟩
def second : Moment := ⟨6,5⟩

theorem change :
    request simple=some (.ordinary (some (.assessed .yes))) ∧
    start (add 3 mid) now=some ⟨1,0⟩ ∧
    effective simple.scope a (add 3 mid).signed second=none ∧
    request (add 3 mid)=none ∧ accepts baseCase 100 (add 3 mid)=none ∧
    request (add 3 second)=none ∧ request (add 3 ⟨6,6⟩)=request simple ∧
    request (add 1 mid)=request simple ∧ request (add 2 mid)=request simple ∧
    request (add 3 mid {a with ref:={a.ref with version:=5}})=request simple ∧
    Order.question (add 3 mid) (law [rule]) {} baseCase (send 100) .yes=none := by
  repeat' first | apply And.intro | rfl

theorem recourse :
    returnTo simple=some (.ordinary (some (.defence .yes))) ∧
    response simple=some (.defence .yes) ∧
    request (add 3 ⟨10,0⟩)=request simple ∧
    returnTo (add 3 mid)=none ∧ returnTo (add 3 ⟨10,0⟩)=none ∧
    response (add 3 ⟨10,0⟩)=none ∧ response (add 3 ⟨11,1⟩)=none ∧
    response (add 3 ⟨11,2⟩)=response simple ∧
    returnTo (add 3 ⟨11,2⟩)=returnTo simple ∧
    returnTo (add 2 ⟨11,1⟩)=returnTo simple ∧
    Order.reply (add 3 ⟨10,0⟩) (law [rule]) .paid paid letters cause (charge paid 45) old=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.LaterParty
