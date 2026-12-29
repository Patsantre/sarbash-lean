import Dogma.NoticeContribution
import Dogma.NoticeRightTests

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Repeat.NoticeService.ByAct.Cases
open NoticeThing (Transfer Mail)
open Tests (t empty box author quote change)
open InRight.Trial (transfer signal)

def c := transfer 31 (.contribution 41)
def job := transfer 31 (.work 41)
def due : Duty := ⟨c.notice,t 12⟩
def track (x : Transfer) (pos := 12) (v := quote) :=
  (inspect v x .ordinary (empty pos)).map (fun y => (y.state,y.duty))

theorem contributionGap :
    Parts.inspect quote c [] (empty 12) = [] ∧
    track c 9 = [] ∧ track c 10 = [(.noConclusion,none)] ∧
    track c 11 = [(.noConclusion,none)] ∧
    track c = [(.ended,some due)] ∧
    track c 10 .delivery = [(.ended,some ⟨c.notice,t 10⟩)] ∧
    track job = [(.ended,some ⟨job.notice,t 12⟩)] ∧
    track (Tests.answer c .no) = [(.noConclusion,none)] ∧
    track (Tests.answer c .unknown) = [(.noConclusion,none),(.ended,some due)] ∧
    track (Tests.answer c .unknown) 12 author = [(.remains,none),(.ended,some due)] ∧
    track (Tests.answer c .conflict) = [] := by
  repeat' first | apply And.intro | rfl

theorem bound :
    track {c with stopped:=some (t 12)} = [(.ended,none)] ∧
    track {c with stopped:=some (t 13)} = [(.ended,some due)] ∧
    track {c with cover:=job.cover} = [(.ended,none)] ∧
    track (change c {c.act.what with object:=.contribution 42}) = [] ∧
    track (change c {c.act.what with giver:=30}) = [] ∧
    track (change c {c.act.what with recipient:=30}) = [] ∧
    track (change c {c.act.what with units:=2}) = [] ∧
    track (transfer 31 (.right 41)) = [] ∧
    track (transfer 31 (.money 41)) = [] := by
  repeat' first | apply And.intro | rfl

def early := signal c 11 15
def sent := signal c 13 14
def other := signal job 13 14
def notes (s : Mail) :=
  (inspect quote c .ordinary s).map fun y =>
    (y.observed.map (·.1),y.duty,y.mail.map (fun r => (r.sent,r.delivered)))

theorem twoLetters :
    notes (box [early,sent]) = [([early,sent],some due,some (.performed,.performed))] ∧
    (Parts.later due (box [early,sent])).letters = [sent] ∧
    notes (box [early]) = [([early],some due,some (.missed,.missed))] ∧
    notes (box [other]) = [([other],some due,none)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.NoticeService.ByAct.Cases
