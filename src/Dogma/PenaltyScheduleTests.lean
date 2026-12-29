import Dogma.PenaltySchedule
import Dogma.FaultTrials
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 48000
namespace Dogma.Forfeit.Period.Trial
open Obligations.Penalty (Tariff)
open Redress
def date (n : Nat) : Moment := ⟨n,0⟩
def debt : Bond := ⟨17,40,8,.agreement,1,2,.doAct,.money 1,7⟩
def events : Delay.Calendar := ⟨debt,date 0,[],[]⟩
def fees (cap : Option Nat := none) : Tariff := ⟨0,10000,cap⟩
def history (t : Tariff) : History :=
  ⟨⟨debt,.delay,date 0,none,.money 1,⟨.contract,t⟩⟩,1,date 64,.business,.text,
   fun d => daily events
     {Fault.Trials.file true Fault.Trials.yes Fault.Trials.yes 64 with wrongful:=⟨date d,.yes⟩}
     (date d)⟩
def book := history (fees none)
def every : Choice := fun _ => true
def abbreviated (h : History) (c : Calendar) : Condition := ⟨h.title,c,7⟩
def total (v : Use) (h : History) (c : Calendar) (n : Nat) :=
  assess v (abbreviated h c) h every n
def full : Reading := ⟨abbreviated book week,.complete,every⟩
def begun : Reading := {full with rounding:=.started}
def choices := [full,begun]
def limit10 := history (fees (some 10))
theorem weekly :
    total .complete book week 6=some 0 ∧ total .complete book week 7=some 70000 ∧
    total .complete book week 8=some 70000 ∧ total .complete book week 14=some 140000 ∧
    total .started book week 7=some 70000 ∧ total .started book week 8=some 140000 ∧
    total .started book week 14=some 140000 ∧ total .complete limit10 week 14=some 100000 ∧
    total .complete book day 8=some 560000 ∧ bill book every 8=some 560000 := by
  repeat' first | apply And.intro | rfl
theorem crossed :
    outcomes book choices [6,8]=[[(6,0),(8,70000)],[(6,70000),(8,140000)]] ∧
    fitsAll book choices [(6,0)]=true ∧ fitsAll book choices [(8,140000)]=true ∧
    fitsAll book choices [(6,0),(8,140000)]=false ∧
    fitsAll book choices [(7,70000),(8,70000),(14,140000)]=true := by
  repeat' first | apply And.intro | rfl



def months : Calendar := ⟨fun i => if i=0 then 31 else 28,
  fun i => by change 0 < (if i=0 then 31 else 28); split <;> decide⟩
theorem twoMonths :
    edge months 1=31 ∧ edge months 2=59 ∧
    count .complete months 30=0 ∧ count .complete months 31=1 ∧
    count .started months 32=2 ∧ count .complete months 58=1 ∧
    count .complete months 59=2 ∧ total .complete book months 59=some 140000 := by
  repeat' first | apply And.intro | rfl
def excused := {book with day:=fun i => if i=4 then {book.day i with late:=false} else book.day i}
def uncertain := {book with day:=fun i => if i=4 then {book.day i with file:={(book.day i).file with wrongful:=⟨date i,.unknown⟩}} else book.day i}
def omitted : Choice := fun d => d != 4
theorem continuity :
    good excused omitted 7=true ∧ good excused every 7=false ∧
    assess .complete full.clause excused omitted 7=none ∧
    assess .complete full.clause excused every 7=none ∧
    good uncertain omitted 7=true ∧ good uncertain every 7=true ∧
    assess .complete full.clause uncertain omitted 7=none ∧
    assess .complete full.clause uncertain every 7=some 70000 ∧
    assess .complete full.clause limit10 every 7=none ∧
    assess .complete {full.clause with base:=8} book every 7=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Period.Trial
