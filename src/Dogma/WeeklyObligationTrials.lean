import Dogma.WeeklyObligation
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 19500000
namespace Dogma.Forfeit.Period.Fixed.Test
open Redress
def principal : Bond := ⟨17,40,8,.agreement,1,2,.doAct,.money 1,21⟩
def debt : Delay.Calendar := ⟨principal,⟨0,0⟩,[],[]⟩
def written : Terms :=
  ⟨⟨principal,.delay,⟨0,0⟩,none,.money 1,⟨.contract,⟨0,0,none⟩⟩⟩,week,7⟩
def s : Story := ⟨debt,⟨15,0⟩,.business,.text,fun d =>
  {Fault.Trials.file true Fault.Trials.yes Fault.Trials.yes 15 with wrongful:=⟨⟨d,0⟩,.yes⟩}⟩
def allDays : Choice := fun _ => true
def choices : List (Choice × Use) := [(allDays,.complete),(allDays,.started)]
def due (n : Nat) (h := s) (x := written) := assess x h allDays .complete n
def cap : Terms := {written with title:={written.title with chosen:=⟨.contract,⟨0,0,some 10⟩⟩}}
theorem seven :
    fits written s choices [(0,0),(6,0),(7,7),(8,7),(14,14)]=true ∧
    fits written s choices [(0,0),(6,7),(7,7),(8,14),(14,14)]=true ∧
    fits written s choices [(6,0),(8,14)]=false ∧
    due 7 s cap=some 7 ∧ due 14 s cap=some 10 ∧ due 15=none := by
  repeat' first | apply And.intro | rfl

def gap := {s with late:={debt with barriers:=[⟨principal,⟨20,21⟩,⟨4,1⟩,⟨4,2⟩,true,false⟩]}}
def border := {s with late:={debt with stops:=[(⟨0,1⟩,⟨8,0⟩)]}}
def third := {written with title:={written.title with obligation:={principal with debtor:=3}}}
theorem interrupted :
    due 7=some 7 ∧ due 7 gap=none ∧ due 3 gap=some 0 ∧
    due 7 border=some 7 ∧ due 8 border=none ∧ due 7 s third=none ∧
    due 14 {s with cut:=⟨14,99⟩}=none ∧ due 7 s {written with price:=0}=none ∧
    Period.valid (clause written gap) (history written gap) allDays 7=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Period.Fixed.Test
