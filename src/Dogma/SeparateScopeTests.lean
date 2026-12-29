import Dogma.SeparateAssessment
import Dogma.SeparateTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

namespace Scope.Tests
open Only (Part Rule)
open SecondLook.Trials (mix mixQ)
def piece (n : Nat) (what := Only.What.restitution) (origin := 25) : Part :=
  ⟨origin,2,1,what,n⟩

def replay (ps : List Part) (r := Rule.exclusive) (i := mix) :=
  (inspect .separate i SecondLook.Trials.letters mixQ r ps).map fun w =>
    (w.2.2,w.2.1.map fun y => (y.separately,y.combined))

def previous (ps : List Part) (r := Rule.exclusive) :=
  (Only.explainAll mix SecondLook.Trials.letters mixQ r ps).2.toOption.isSome

theorem quoteAndMoney :
    previous [piece 43] = false ∧ previous [piece 43 .substituteLosses] = false ∧
    replay [piece 43] = some (.yes,[([.ordinary (.includePart 0)],true)]) ∧
    replay [piece 44] = some (.no,[([.ordinary (.over 43)],false)]) ∧
    replay [piece 60] = some (.no,[([.ordinary (.over 43)],false)]) ∧
    replay [piece 43 .substituteLosses] = some (.no,[([.ordinary .excluded],false)]) ∧
    replay [piece 43 .substituteLosses] .object = some (.no,[([.ordinary .outside],false)]) ∧
    replay [piece 43 .independent] = some (.no,[([.ordinary .separate],false)]) := by
  repeat' first | apply And.intro | rfl

theorem sum :
    replay [piece 22,piece 21] =
      some (.yes,[([.ordinary (.includePart 21),.ordinary (.includePart 22)],true)]) ∧
    replay [piece 22,piece 22] =
      some (.no,[([.ordinary (.includePart 21),.ordinary (.includePart 21)],false)]) ∧
    replay [piece 43,piece 17] =
      some (.no,[([.ordinary (.includePart 0),.ordinary (.includePart 26)],false)]) ∧
    replay [piece 1 .restitution 20] = some (.no,[([.retained],false)]) ∧
    replay [{piece 43 with against:=4}] = some (.no,[([.ordinary .wrongParties],false)]) ∧
    replay [piece 43 .restitution 50] = some (.no,[([.ordinary .noSource],false)]) ∧
    replay [piece 1 .restitution 10] .exclusive (Separate.Trials.ownChange 5) =
      some (.no,[([.ordinary .noSource],false)]) := by
  repeat' first | apply And.intro | rfl
end Scope.Tests

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
