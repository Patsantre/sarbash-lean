import Dogma.ImmediateObstruction
import Dogma.ImmediateInventoryTests
set_option autoImplicit false
set_option maxRecDepth 41000
set_option maxHeartbeats 14000000
namespace Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Choice.Tests
open Life Life.Ledger Mixed Revision Integrated Common Pilot Samples
def answers (i : Integrated.Request) (s : Packet) (q : Question) :=
  (report i s q).toOption.map fun r => r.2.map diagnose
def unified := {rigid with plan:={rigid.plan with notice:=⟨.delivery,.literal⟩}}
def separate := {unified with unit:=.each}
def closed := {decision with basis:=.both}

theorem histories :
    answers jointly at80 rigid=some [(true,[],[4],[5])] ∧
    answers jointly at80 unified=some [(true,[.repeatRegress],[4],[])] ∧
    answers Pair.Trials.twoCosts at80 unified=some [] ∧
    answers Pair.Trials.twoCosts at80 separate=some [(true,[],[5],[4])] ∧
    answers Pair.Trials.twoDirect at80 unified=some [(true,[.refund],[],[4,5])] ∧
    answers (two 0) timelyMail closed=some [(false,[],[4],[4])] ∧
    answers (two 0) lateMail decision=some [(true,[.refund,.repeatRegress],[],[])] ∧
    answers (two 2) questionMark decision=some [] ∧
    answers (two 2) uncertainMail decision=none := by
  repeat' first | apply And.intro | rfl

theorem cannotReduce : ¬∃ f : Bool → Bool, ∀ i s q,
    ((answers i s q).map (fun ts => ts.map (fun v => f v.1))) =
    ((answers i s q).map (fun ts => ts.map (fun v => v.2.1.isEmpty))) := by
  rintro ⟨f,h⟩
  have x : [f true]=[true] := Option.some.inj (h jointly at80 rigid)
  have y : [f true]=[false] := Option.some.inj (h jointly at80 unified)
  have := x.symm.trans y
  cases this

end Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Choice.Tests
