import Dogma.MixedPatrol
import Dogma.StaffPathTests
import Dogma.MixedDecisionTests
set_option autoImplicit false
set_option maxHeartbeats 9700000
namespace Dogma.Redress.Shared.Division.Lamps.Tests
open Actors.Tasks.Tests (orders action kind)
open Division.Tests (one shared clear)
open Fault.Trials (day)
def guard := {Actors.Trials.debt with object:=.service 72,units:=1}
def theft : Incident := ⟨guard,day 5,.defective⟩
def duty := counterpart guard 2 72
def harm := {Actors.Trials.loss with units:=8}
def f := {Actors.Trials.fault with breach:=theft,grade:=some (day 5,.simple)}
def post := action 41 30 11 [] (day 4)
def failed : Actors.Tasks.Cause.Row := ⟨post,some ⟨post,theft,⟨day 5,.yes⟩⟩⟩
def premises : Case :=
  ⟨f,72,duty,day 3,harm,⟨kind,orders guard 31⟩,[failed],[],
    ⟨theft,duty,day 3,harm,day 6,true,.yes⟩,day 7⟩
def lamp (t : Moment) : Item Delivery := ⟨42,0,t,⟨2,20,10,.work 72,1⟩⟩
def late (t : Moment) := {premises with installed:=[lamp t]}
def correct (b : Evidence) (c : Bool) :=
  {premises with findings:={premises.findings with blame:=b,causal:=c}}
def receipt : Item Delivery := ⟨47,0,day 6,⟨6,10,20,.money 2,4⟩⟩
def allocation (x : Case) (n : Nat) (s : Option Scale := none) (ys : Money.Payments:=[]) :=
  (ask x s n (day 8) ys).map (fun z => z.2.2)
def oneWay (x : Case) := (result x).map Prod.snd

theorem gate :
    oneWay premises=[shared] ∧ oneWay (late (day 3))=[clear] ∧
    oneWay (late (day 4))=[clear] ∧ oneWay (late (day 5))=[clear] ∧
    oneWay (late ⟨5,1⟩)=[shared] ∧
    oneWay {premises with installed:=[{lamp (day 3) with deal:=8}]}=[shared] ∧
    oneWay {premises with installed:=[{lamp (day 3) with uid:=41}]}=[] ∧
    oneWay (correct .no true)=[clear] ∧ oneWay (correct .yes false)=[clear] ∧
    oneWay (correct .unknown true)=[clear,shared] ∧
    oneWay (correct .conflict true)=[] ∧ oneWay {premises with patrol:=[]}=[] ∧
    oneWay {premises with file:={f with grade:=none}}=[] ∧
    oneWay {premises with patrol:=[{failed with finding:=none}]}=[] ∧
    oneWay {premises with site:=76}=[] ∧ oneWay {premises with due:=day 4}=[] ∧
    oneWay {premises with due:=day 5,findings:={premises.findings with promised:=day 5}}=[clear] := by
  repeat' first | apply And.intro | rfl

theorem parts :
    allocation premises 0=[] ∧ allocation premises 8=[] ∧
    allocation premises 2=[⟨2,6,0⟩] ∧ allocation premises 4=[⟨4,4,0⟩] ∧
    allocation premises 2 (some ⟨1,4⟩)=[⟨2,6,0⟩] ∧
    allocation premises 4 (some ⟨1,4⟩)=[] ∧
    allocation premises 2 (some ⟨1,4⟩) [receipt]=[⟨2,2,0⟩] ∧
    allocation premises 2 none [{receipt with uid:=41}]=[] ∧
    allocation premises 2 none [{receipt with what:={receipt.what with giver:=30}}]=[⟨2,6,0⟩] ∧
    allocation (late (day 4)) 0=[⟨0,8,0⟩] ∧
    allocation (correct .no true) 0=[⟨0,8,0⟩] ∧ allocation (correct .yes false) 2=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Lamps.Tests
