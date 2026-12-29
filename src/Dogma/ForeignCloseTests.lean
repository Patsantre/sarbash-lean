import Dogma.ForeignClose
import Dogma.OffsetUndated
import Dogma.OffsetKnowledgeChecks
set_option autoImplicit false
set_option maxHeartbeats 7700000
set_option maxRecDepth 26000
namespace Dogma.Offset.ForeignClose.Tests
open Revision
def sample (d : Pair) := {Public.proper with pair:=d}
def result (d : Pair) :=
  let f := Public.Knowledge.Sample.date (sample d) 10 1
  (Public.Knowledge.inspect .delivery {} f Integrated.strict).2

theorem posted (m v u p z) (h : (Public.Knowledge.inspect m v u p).2=some z)
    (other : reciprocal u.pair.active.b u.pair.passive.b=false) :
    (∃ t, u.pair.delegated=some t ∧ t.frame.intact=true ∧ Foreign.must v.parties t=true ∧
      t.frame.proposal.what.giver≠u.pair.passive.b.debtor) ∧
    z.net=min (min u.pair.passive.b.units u.pair.active.b.units) u.pair.notice.what.amount ∧
    z.left+z.net=u.pair.passive.b.units ∧ z.counter+z.net=u.pair.active.b.units ∧ z.cash=0 := by
  obtain ⟨⟨_,_,j,k,_⟩,_⟩ := (Public.Knowledge.proof_iff ..).mp h
  exact lowered _ _ _ _ ((one_iff ..).mpr ⟨j,k⟩) other

theorem testCases :
    result (story [next,first])=none ∧
    result (story [first,next])=some ⟨40,0,0,60⟩ ∧
    result (story [])=some ⟨40,0,0,60⟩ ∧
    result (story [{first with time:=⟨8,1⟩}])=none ∧
    result (Undated.replace good .missing)=some ⟨40,0,0,60⟩ ∧
    result (Undated.alone .missing)=none ∧
    result (Undated.alone .demand)=none ∧
    result (bar .lifeHealth)=none ∧
    result (request 60 60 none)=none ∧
    result (changeActive good {good.active.b with object:=.money 2})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.ForeignClose.Tests
