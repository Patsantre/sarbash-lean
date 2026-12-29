import Dogma.MercySilence
import Dogma.MercyTrials
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
namespace Dogma.Mercy.Notice.Silence.Tests
open Notice.Tests (a b dispatch stamp money)
def paper : Offer := ⟨b,a.notice.message,60,Mercy.Trials.wantsCash,true⟩
def appeal (xs) := {a with notice:={a.notice with mailed:=xs}}
def docket (xs := ([] : List (Item Forgiveness.Rejection))) : Docket :=
  ⟨appeal xs,paper,⟨1,1⟩,stamp 4,[],.yes⟩
def objection := docket [dispatch.sent]
def harmed := {a.notice.message with what:={a.notice.message.what with harmsRights:=true}}
def interest : Interest := ⟨3,9,4,true,true⟩
def block := {docket with
  facts:={a with notice:={a.notice with message:=harmed}},
  original:={paper with letter:=harmed},rights:=[interest]}
theorem dispatching :
    run docket=some (.discharged ⟨1,1⟩,⟨60,40,0,30⟩) ∧
    run objection=some (.objected,⟨0,70,30,0⟩) ∧
    run (docket [{dispatch.sent with time:=stamp 3}])=some (.objected,⟨0,70,30,0⟩) ∧
    run (docket [{dispatch.sent with time:=⟨3,25⟩}])=some (.discharged ⟨1,1⟩,⟨60,40,0,30⟩) ∧
    (agreement docket).debtorYes=true ∧ (agreement objection).debtorYes=false ∧
    (agreement block).debtorYes=true ∧ run block=some (.rightsHarmed,⟨0,70,30,0⟩) := by
  repeat' first | apply And.intro | rfl
theorem controls :
    run {docket with rights:=[interest]}=none ∧ run {docket with complete:=.unknown}=none ∧
    run {docket with seen:=stamp 2}=none ∧ run {docket with received:=⟨1,0⟩}=none ∧
    run {docket with facts:={a with amount:=100}}=none ∧
    run {docket with original:={paper with bond:={b with object:=.money 2}}}=none ∧
    run {docket with facts:={a with paid:=[money a.notice.message.time]}}=none ∧
    run (docket [{dispatch.sent with uid:=12}])=none ∧
    run (docket [{dispatch.sent with time:=⟨1,3⟩}])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Mercy.Notice.Silence.Tests
