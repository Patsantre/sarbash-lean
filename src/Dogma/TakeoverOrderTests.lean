import Dogma.TakeoverOrder
import Dogma.TakeoverReturnTests
set_option autoImplicit false
set_option maxHeartbeats 11500000
namespace Dogma.Assumption.Takeover.Order.Tests
open Secondary.Special.Priority Secondary.Means.Instant.Presentation
open Takeover.Tests (simple baseCase)
open Takeover.Return.Tests (paid cause letters)
open Secondary.Triangle.Opposition.Tests (old charge)
def rule : Norm := ⟨211,.other 30,.statute,matter baseCase.relation,.procedure,⟨2,2⟩,⟨6,5⟩,.yes⟩
def former := {rule with start:=⟨2,1⟩,finish:=⟨6,4⟩}
def law (ls : List Norm) (d:=Dates.second) (g:=Evidence.yes) : Sources := ⟨ls,g,d⟩
def demand (ls : List Norm) (d:=Dates.second) (g:=Evidence.yes) :=
  question simple (law ls d g) {} baseCase (send 100) .yes
def respond (ls : List Norm) (d:=Dates.second) :=
  reply simple (law ls d) .paid paid letters cause (charge paid 45) old

theorem selection :
    demand []=some (.ordinary (some (.assessed .yes))) ∧
    demand [rule]=some (.special .second rule) ∧
    demand [{rule with source:=.contract}]=demand [] ∧
    demand [{rule with topic:=.recourse}]=demand [] ∧
    demand [{rule with topic:=.amount}]=demand [] ∧
    demand [{rule with scope:={rule.scope with debtor:=3}}]=demand [] ∧
    demand [{rule with governs:=.unknown}]=some (.unresolved .second) ∧
    demand [rule,{rule with id:=212}]=some (.unresolved .second) ∧
    demand [] .second .unknown=some (.unresolved .second) ∧
    demand [former]=demand [] ∧ demand [former] .each=some (.special .first former) ∧
    demand [rule] .each=some (.special .second rule) ∧
    respond []=some (.ordinary (some (.defence .yes))) ∧
    respond [rule]=some (.special .second rule) ∧
    respond [former]=respond [] ∧ respond [former] .each=some (.special .first former) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Order.Tests
