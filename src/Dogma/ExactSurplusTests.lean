import Dogma.ExactSurplusLaw
import Dogma.ReleaseExcessTests
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1800000

namespace Dogma.Redress.Release.Later.Extra.Quantity.Tests
open Extra.Trials

def only := hand 1 2 false .no
def exactTerms := Terms.mk only.order true
def both : Signatures := [(11,exactTerms),(19,exactTerms)]
def specific := {extension with surplus := [⟨false,false,false⟩]}
def view (v : Accepted.View) (u : Instruction) (f := only) (ss := both) (t:=Trials.close) :=
  (Quantity.run ss v Trials.table u f t).map fun e =>
    (e.2.current.tender.act.paidBoth,e.2.current.tender.paymentReleases,
      e.2.current.debt,e.2.current.units)

theorem quantity :
    Extra.run .acceptance Trials.table regular only Trials.close = [] ∧
    PlaceRelease.grade only = .yes ∧
    Accepted.conforms only = false ∧
    only.faulty = false ∧
    view .acceptance regular = [(true,false,.remains,some 1)] ∧
    view .qualitySurvives regular = [(true,false,.remains,some 1)] ∧
    view .quotation regular = [(true,false,.noConclusion,none)] ∧
    view .acceptance regular only [] = [] ∧
    view .acceptance regular only [(11,exactTerms),(19,⟨only.order,false⟩)] = [] ∧
    view .acceptance regular only [(11,exactTerms),(19,⟨(hand 3 3 false .no).order,true⟩)] = [] := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    view .acceptance extension = [(true,false,.remains,some 1)] ∧
    view .acceptance specific = [(true,true,.ended,some 0)] ∧
    view .acceptance specific only both ⟨2,0⟩ = [(false,false,.remains,some 1)] ∧
    view .acceptance specific {only with awards:=[damages]} = [(false,false,.remains,some 1)] ∧
    view .acceptance specific {only with awards:=[damages,penalty,penalty]} = [] ∧
    view .acceptance specific {only with otherGround:=true} = [] ∧
    view .acceptance regular (hand 1 2 false .yes) = [] ∧
    view .acceptance {regular with onAccount:=.yes} (hand 1 2 false .yes) =
      [(true,false,.ended,some 0)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Later.Extra.Quantity.Tests
