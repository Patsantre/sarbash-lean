import Dogma.InterestEpisode
import Dogma.InterestCompetitionTests
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000
namespace Dogma.Overdue.Period.Competition.Episode.Tests
open Competition.Tests (file f t special request paid)
open Period.Tests (hold yearly)
def breach := {t with id:=41}
def link : Link := ⟨breach,hold.fact,.retention,.yes⟩
def penalty := {file with sanction:=some {f with event:=breach}}
def next := {hold.fact with decision:=23,dated:=⟨4,3⟩}
def refile := {link with report:=next}
def ask (a : File) (k := link) (v := Injury.Selection.Lock.request) :=
  (evaluate a k v Trials.responsible yearly 365 (fun _ => 365)).map fun xs =>
    xs.map fun e => (e.rule,e.total)
def entry (x : Item Overlap.Plea) := {x with what:={x.what with event:=breach}}
def letters := {penalty with
  history:=[entry request,entry paid],exception:=some {special .choose with event:=breach}}

theorem hearing :
    ask penalty=some [(.penalty,some (0,300))] ∧
    ask (update penalty next) refile=some [(.penalty,some (0,300))] ∧
    ask (update penalty next) link=none ∧
    ask penalty {link with event:={breach with id:=42}}=some [(.interest,some (300,0))] ∧
    ask penalty {link with event:={breach with id:=22}}=none ∧
    ask penalty {link with event:={breach with stamp:=⟨3,12⟩}}=none ∧
    ask penalty {link with identified:=.unknown}=none ∧
    ask letters=some [(.penalty,some (0,300))] ∧
    ask (update letters next) refile .recovery=some [(.interest,some (300,0))] ∧
    ask letters {link with event:={breach with id:=12}}=none ∧
    ask letters {link with event:={breach with id:=21}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Competition.Episode.Tests
