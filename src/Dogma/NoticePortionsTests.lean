import Dogma.NoticeFollowup
import Dogma.NoticeServiceTests
set_option autoImplicit false
namespace Dogma.Repeat.NoticeService.Parts.Probe
open Tests (t svc author box send change)
open NoticeThing (Transfer Letter Mail)
open Accepted.Completion (Scope)

def first : Part :=
  ⟨⟨⟨60,51,t 8,⟨7,1,2,.service 41,1⟩⟩,9,true⟩,false,⟨59,51,t 9,⟨2,7,60,.yes⟩⟩⟩

def finish (n : Nat) := change svc {svc.act.what with units := n}

def due (v : Scope) (x : Transfer) (ps : List Part) (s := box []) :=
  (inspect v x ps s).map Row.duty

def note (x : Transfer) (p u : Nat) (ev := Evidence.yes) :=
  send x p (some ⟨t u,ev⟩)

def before := note Tests.later 9 15
def again := note Tests.later 13 14
def both := box [before,again]

def verdicts (x : Transfer) (ps : List Part) (s : Mail) :=
  (inspect author x ps s).map fun y => y.mail.map (fun r => (r.sent,r.delivered))

theorem oneAndThree :
    Tests.duties author (finish 3) = [] ∧
    due author (finish 3) [first] = [some ⟨.goods svc.file.debt (finish 3).act 3 81,t 12⟩] ∧
    due .delivery (finish 3) [first] = [some ⟨(finish 3).notice,t 10⟩] ∧
    due author (finish 3) [first] {box [] with asOf := t 11} = [none] ∧
    total (finish 2) [first] = 3 ∧ due author (finish 2) [first] = [] ∧
    due author (finish 4) [first] = [] ∧ due author (finish 3) [] = [] := by
  repeat' first | apply And.intro | rfl

theorem casesRejected :
    due author (finish 3) [{first with reply := {first.reply with uid := 62}}] = [] ∧
    due author (finish 3) [{first with goods := {first.goods with place := 8}}] = [] ∧
    due author (finish 3) [{first with reply := {first.reply with what := ⟨2,7,60,.unknown⟩}}] = [] ∧
    due author (finish 3) [{first with reply := {first.reply with what := ⟨1,7,60,.yes⟩}}] = [] ∧
    due author (finish 3) [{first with reply := {first.reply with time := t 10}}] = [] ∧
    due author (finish 3) [{first with goods := {first.goods with act :=
      ⟨60,51,t 8,⟨7,4,2,.service 41,1⟩⟩}}] = [] := by
  repeat' first | apply And.intro | rfl

theorem earlyThenCorrect :
    Tests.readings author Tests.later both = [none] ∧
    due author Tests.later [] both = [some ⟨Tests.later.notice,t 12⟩] ∧
    (inspect author Tests.later [] both).map Row.observed =
      [[(before,.dated ⟨t 15,.yes⟩),(again,.dated ⟨t 14,.yes⟩)]] ∧
    verdicts Tests.later [] both = [some (.performed,.performed)] ∧
    verdicts Tests.later [] (box [again,before]) = [some (.performed,.performed)] ∧
    verdicts Tests.later [] (box [before]) = [some (.missed,.missed)] ∧
    verdicts Tests.later [] (box [again,again]) = [none] ∧
    verdicts Tests.later [] (box [{before with message := {before.message with recipient := 4}},again]) =
      [none] := by
  repeat' first | apply And.intro | rfl

theorem sharedCourse :
    verdicts (finish 3) [first] (box [note (finish 3) 9 15,note (finish 3) 13 14 .no]) =
      [some (.performed,.missed)] ∧
    verdicts (finish 3) [first] (box [note (finish 2) 9 15,note (finish 3) 13 14]) = [none] ∧
    verdicts (finish 3) [first] (box [note (finish 3) 12 15,note (finish 3) 13 14]) =
      [some (.performed,.performed)] ∧
    inspect author svc [] (box [Tests.received]) =
      Tests.run author svc (box [Tests.received]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.NoticeService.Parts.Probe
