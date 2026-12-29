import Dogma.CessionAgentDate
import Dogma.CessionOwnCostTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace Dogma.Cession.Defence.Failure.Tests
open Redress Redress.Cooperate
open Mail.Trials (changeOf u)

def reviewAt (m : Moment) (e : Evidence) (more : List Agent := [])
    (close : Option Moment := some ⟨9,1⟩) (personal : Moment := ⟨8,1⟩) :=
  let a : Agent := ⟨77,6,17,7,.mandate,true,⟨m,e⟩⟩
  let d := {found .yes close with personal:=⟨personal,.yes⟩,agents:=a::more}
  run block d {harm with units:=23} [move,earlier 37,changeOf u]
def toDebtor := some (2,6,23,7)
def timely : Agent := ⟨77,6,17,7,.law,true,⟨⟨7,2⟩,.yes⟩⟩

theorem representation :
    reviewAt ⟨1,1⟩ .yes = toDebtor ∧
    reviewAt ⟨1,1⟩ .yes = reviewAt ⟨1,1⟩ .unknown ∧
    reviewAt ⟨5,3⟩ .yes = toDebtor ∧
    reviewAt ⟨5,4⟩ .yes = none ∧
    reviewAt ⟨9,1⟩ .yes = none ∧
    reviewAt ⟨9,2⟩ .yes = toDebtor ∧
    reviewAt ⟨1,1⟩ .yes [timely] = none ∧
    reviewAt ⟨1,1⟩ .yes [{timely with who:=88}] = toDebtor ∧
    reviewAt ⟨1,1⟩ .yes [{timely with byWhom:=7}] = toDebtor ∧
    reviewAt ⟨6,2⟩ .yes [] (some ⟨9,1⟩) ⟨1,1⟩ = toDebtor ∧
    reviewAt ⟨1,1⟩ .no [] none = none ∧
    reviewAt ⟨6,1⟩ .no [] none = toDebtor := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Defence.Failure.Tests
