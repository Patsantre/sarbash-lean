import Dogma.SecondaryMembers
import Dogma.SecondaryPrefixTests
import Dogma.SecondaryCapitalTests
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace Dogma.Secondary.Means.Instant.Presentation.Members.Tests
open Capital
open Dogma.Secondary.Trials Test
open Dogma.Secondary.Means.Instant.Presentation.Prefix.Tests (book)

def put (i p n d k : Nat) : Entry := ⟨i,8,⟨d,k⟩,⟨71,p,2,.money 1,n⟩⟩
def owe (n : Nat) : Entry := ⟨14,17,⟨2,0⟩,⟨7,2,1,.money 1,n⟩⟩
def old := put 10 3 60 0 2
def now := put 11 4 39 1 3
def extra := put 15 4 1 6 2
def paidCo (n := 40) (ys : List Entry := []) : Company :=
  ⟨Capital.Tests.charter,⟨0,1⟩,.yes,noOther,(book []).history,bank 0,old::now::owe n::ys⟩
def test (v : OnDate) (a := paidCo) (n := 60) (p := 3) :=
  inquire v {} a {send n with what:={(send n).what with against:=p}}

theorem joint :
    test .whenAsked=some (.inside (.assessed .yes)) ∧
    test .whenAsked paidCo 60 4=test .whenAsked ∧ test .whenAsked paidCo 60 5=some .outside ∧
    test .whenAsked paidCo 61=some (.inside (.assessed .no)) ∧
    test .whenAsked (paidCo 100)=some (.inside (.spent 0)) ∧
    test .whenAsked (paidCo 103)=some (.inside (.spent 3)) ∧
    test .whenAsked (paidCo 41)=some (.inside (.oversized 59)) ∧
    test .whenAsked (paidCo 40 [extra])=some .outside ∧
    test .atBirth (paidCo 40 [extra])=some (.inside (.assessed .yes)) ∧
    test .whenAsked (paidCo 40 [{extra with time:=⟨6,6⟩}])=test .whenAsked := by
  repeat' first | apply And.intro | rfl

def atStart : Company := {paidCo with tape:=[old,put 11 4 40 0 3,owe 40]}
theorem cutoff :
    test .atBirth atStart=some .outside ∧ test .whenAsked atStart=some .outside ∧
    test .whenAsked {atStart with acceptedFrom:=⟨0,3⟩}=none ∧
    test .atBirth {paidCo with holds:=.unknown}=none ∧
    test .whenAsked (paidCo 40 [{extra with time:=cut}])=none ∧
    test .whenAsked (paidCo 40 [{extra with uid:=8}])=none ∧
    test .whenAsked (paidCo 40 [{extra with uid:=14}])=none ∧
    test .whenAsked {paidCo with tape:=[old,now,{owe 40 with what:=⟨7,2,3,.money 1,40⟩}]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Means.Instant.Presentation.Members.Tests
