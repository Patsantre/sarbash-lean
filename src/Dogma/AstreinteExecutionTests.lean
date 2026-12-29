import Dogma.AstreinteOther
import Dogma.AstreinteKeepTests
import Dogma.WorkPositive
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Redress.Nature.Choice.Act.Execution.Tests
open Trials (reading)
open Replacement.Action (trade)
open Preserve (Matter)
open Preserve.Tests (facts loss fee pay)

def work := {Act.Tests.r with x:=trade 1}
def waitFor (p : Policy) (r : Record) (d i : Nat) := examine p .principles r ⟨d,i⟩
def handed (m : ModeOfReceipt) (o : Object) : Receipt :=
  ⟨⟨41,4,⟨10,4⟩,⟨7,2,3,o,1⟩⟩,m⟩
def task (o : Object) (second : Bool) : Record :=
  let suit := {Trials.claim {Cases.part with object:=o} with alternative:=second}
  {work with x:={work.x with case:={work.x.case with suit:=suit}}}
def zero := {work with award:=0}
def done := {work with delivered:=some (handed .voluntary (.work 51))}

theorem force :
    observe reading .principles work ⟨8,4⟩=none ∧
    waitFor reading work 8 3=some (false,false,none,0) ∧
    waitFor reading work 8 4=some (true,true,none,0) ∧
    waitFor reading work 11 1=some (true,true,none,22) ∧
    waitFor reading zero 11 1=some (true,true,none,0) ∧
    waitFor reading {zero with effective:=none} 11 1=some (false,false,none,0) ∧
    waitFor reading done 10 3=some (true,true,none,11) ∧
    waitFor reading done 10 4=some (true,false,some .voluntary,11) ∧
    waitFor reading {work with delivered:=some (handed .enforced (.work 51))} 10 4=none ∧
    waitFor reading {work with delivered:=some (handed .voluntary (.work 52))} 10 4=none ∧
    waitFor reading (task (.service 71) false) 11 1=some (true,true,none,22) ∧
    waitFor reading (task (.work 51) true) 11 1=none ∧
    waitFor Trials.literal (task (.work 51) true) 11 1=some (true,true,none,22) ∧
    waitFor ⟨.openRule,.barred⟩ zero 11 1=none ∧
    waitFor reading {work with x:=trade 0} 11 1=none := by
  repeat' first | apply And.intro | rfl

def history (k : Breach) (xs : Cash) : Matter :=
  let m := facts k xs
  {m with i:={m.i with debt:=work.x.case.suit.obligation}}
def result (k : Breach) (xs : Cash) (r : Record:=work) (g:=Evidence.yes) :=
  damages reading .principles (history k xs) r loss g
def before (k : Breach) (v : Preserve.Route) :=
  Preserve.join reading .principles (Preserve.ordinary loss .yes) (history k []) v

theorem other :
    before .missing .ordinary=[(.ordinary,some 7)] ∧
    before .missing (.filed work.x.case.suit ⟨7,3⟩)=[(.filed,some 7)] ∧
    before .missing (.decided work)=[] ∧
    result .missing []=[(⟨0,22,0⟩,some 7)] ∧
    result .defective []=[(⟨0,22,0⟩,some 7)] ∧
    result .missing [] zero=[(⟨0,0,0⟩,some 7)] ∧
    result .missing [fee]=[(⟨11,11,0⟩,some 7)] ∧
    result .defective [fee,pay]=[(⟨11,11,0⟩,some 5)] ∧
    result .missing [pay]=[(⟨0,22,0⟩,some 5)] ∧
    result .missing [fee] work .no=[(⟨11,11,0⟩,none)] ∧
    result .missing [fee] work .conflict=[] ∧
    result .missing [fee,fee]=[] ∧
    result .missing [] (task (.work 52) false)=[] ∧
    result .missing [] done=[] ∧
    damages reading .principles {history .missing [] with given:=done.delivered.map Receipt.e}
      done loss .yes=[(⟨0,11,0⟩,some 7)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Nature.Choice.Act.Execution.Tests
