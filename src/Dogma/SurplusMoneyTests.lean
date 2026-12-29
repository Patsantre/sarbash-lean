import Dogma.SurplusMoneyProof
import Dogma.ExactSurplusTests
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9600
namespace Dogma.Redress.Release.Later.Extra.Quantity.Separate.Examples
open Extra.Trials Tests
def pending := hand 1 2 false .unknown
def unsure := {regular with onAccount:=.unknown}
def special (e : Evidence) :=
  {specific with clause:=signed e, onAccount:=.unknown}
def lower : Signatures := [(11,⟨only.order,false⟩),(19,⟨only.order,false⟩)]

theorem ordinary :
    view .acceptance unsure pending = [] ∧
    effect Tests.both table unsure pending Trials.close = .one (true,false) ∧
    (views Tests.both table unsure pending Trials.close).length = 4 ∧
    (samePart Tests.both table unsure pending Trials.close).length = 2 ∧
    remaining Tests.both .acceptance table unsure pending Trials.close = .differs ∧
    remaining Tests.both .qualitySurvives table unsure pending Trials.close = .differs ∧
    remaining Tests.both .quotation table unsure pending Trials.close = .missing ∧
    remaining Tests.both .acceptance table unsure only Trials.close = .one 1 ∧
    remaining Tests.both .acceptance table unsure (hand 1 2 false .yes) Trials.close = .one 0 ∧
    remaining Tests.both .acceptance table regular (hand 1 2 false .yes) Trials.close = .empty ∧
    effect Tests.both table regular (hand 1 2 false .yes) Trials.close = .one (true,false) := by
  repeat' first | apply And.intro | rfl

theorem another :
    effect Tests.both table (special .yes) pending Trials.close = .one (true,true) ∧
    remaining Tests.both .acceptance table (special .yes) pending Trials.close = .one 0 ∧
    effect Tests.both table (special .yes) pending ⟨2,0⟩ = .one (false,false) ∧
    effect Tests.both table (special .unknown) pending ⟨2,0⟩ = .one (false,false) ∧
    effect Tests.both table (special .unknown) pending Trials.close = .differs ∧
    effect Tests.both table (special .conflict) pending Trials.close = .empty ∧
    effect Tests.both table unsure {pending with awards:=[damages,penalty,penalty]} Trials.close = .empty ∧
    effect Tests.both table unsure {pending with otherGround:=true} Trials.close = .empty := by
  repeat' first | apply And.intro | rfl

theorem measureCheck :
    measure Tests.both pending = .exact ∧
    measure lower pending = .lowerBound ∧
    measure [] pending = .unproved ∧
    measure (Tests.both ++ lower) pending = .disputed ∧
    effect (Tests.both ++ lower) table unsure pending Trials.close = .empty ∧
    effect lower table unsure pending Trials.close = .empty ∧
    effect [] table unsure pending Trials.close = .empty := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Release.Later.Extra.Quantity.Separate.Examples
