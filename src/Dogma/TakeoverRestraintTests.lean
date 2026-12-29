import Dogma.TakeoverRestraint
import Dogma.TakeoverTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.Conduct.Joined.Trials
open CommonFrame (Activity)

def act := Takeover.Tests.a
def secret := {act with clause:=.ordinary,subject:={act.subject with
    conduct:=.abstain,object:=.information 23,units:=1}}
def signs (x : Text) : List Signature :=
  [⟨x,1,⟨1,8⟩⟩,⟨x,2,⟨2,0⟩⟩]
def stop : Moment := ⟨3,0⟩
def joinAt : Moment := ⟨2,0⟩
def window : RestraintDuty.Window := ⟨⟨1,0⟩,stop,4⟩
def say (a : Person) (t : Moment) (id := 7) : Item Activity :=
  ⟨id,7,t,⟨a,.information 23,4⟩⟩
def file (xs : List (Item Activity) := []) (t := stop) (c := Evidence.yes) (x := secret) : Case :=
  ⟨.originalParties,x,signs x,window,.yes,⟨t,c,xs⟩⟩
def check (xs : List (Item Activity)) (t := stop) (c := Evidence.yes) :=
  assess (file xs t c) .context
def subs := {secret with clause:=.subsidiary}
def after := {secret with delay:=some ⟨2,3⟩}

theorem newLink (w : Word.View) :
    Takeover.effective .allThree secret (signs secret) stop=none ∧
    findings .allThree secret (signs secret) stop .yes w=some (joinAt,[.both]) ∧
    assess (file []) w=some (joinAt,.completed,.completed) ∧
    assess {file [] with transferable:=.unknown} w=none ∧
    assess {file [] with transferable:=.no} w=none ∧
    assess {file [] with signatures:=[⟨secret,1,⟨1,8⟩⟩,⟨act,2,joinAt⟩]} w=none ∧
    assess (file [] ⟨1,9⟩) w=none ∧
    assess (file [] joinAt) w=some (joinAt,.stillRunning,.stillRunning) := by
  cases w <;> repeat' first | apply And.intro | rfl

theorem conduct :
    check [say 2 ⟨1,9⟩]=some (joinAt,.completed,.completed) ∧
    check [say 3 ⟨1,9⟩]=some (joinAt,.violation,.completed) ∧
    check [say 2 joinAt]=some (joinAt,.completed,.violation) ∧
    check [say 2 stop]=some (joinAt,.completed,.violation) ∧
    check [say 2 ⟨3,1⟩]=some (joinAt,.completed,.completed) ∧
    check [] stop .unknown=some (joinAt,.incompleteData,.incompleteData) ∧
    check [say 3 ⟨1,9⟩,say 2 joinAt 8]=some (joinAt,.violation,.violation) ∧
    check [say 3 ⟨1,9⟩,say 2 joinAt]=none ∧
    check [{say 2 joinAt with what:=⟨2,.information 24,4⟩}]=some (joinAt,.completed,.completed) ∧
    check [{say 2 joinAt with what:=⟨2,.information 23,5⟩}]=some (joinAt,.completed,.completed) ∧
    check [say 2 stop] joinAt=some (joinAt,.stillRunning,.stillRunning) := by
  repeat' first | apply And.intro | rfl

theorem priority :
    findings .allThree subs (signs subs) stop .yes .inclusive=some (joinAt,[]) ∧
    findings .allThree subs (signs subs) stop .yes .context=some (joinAt,[.secondary]) ∧
    findings .allThree after (signs after) ⟨2,2⟩ .yes .context=none ∧
    assess (file [say 2 ⟨2,2⟩] stop .yes after) .context=some (⟨2,3⟩,.completed,.completed) ∧
    assess (file [say 2 ⟨2,3⟩] stop .yes after) .context=some (⟨2,3⟩,.completed,.violation) := by
  repeat' first | apply And.intro | rfl

theorem early :
    RestraintDuty.order secret.subject window ⟨0,9⟩=none ∧
    RestraintDuty.order secret.subject window ⟨1,0⟩=some ⟨1,3,.abstain,.information 23,1⟩ ∧
    RestraintDuty.order secret.subject window ⟨3,1⟩=none ∧
    RestraintDuty.assess secret.subject window ⟨⟨1,0⟩,.yes,[]⟩=some .stillRunning ∧
    RestraintDuty.assess secret.subject window ⟨stop,.yes,[]⟩=some .completed ∧
    RestraintDuty.assess {secret.subject with debtor:=1} window ⟨stop,.yes,[]⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Conduct.Joined.Trials
