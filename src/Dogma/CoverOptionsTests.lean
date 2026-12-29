import Dogma.CoverOptions
import Dogma.CoverReturnTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace Dogma.Redress.Release.Worth.Ending.Options.Tests
open Ending.Tests (notice letter final silence history)
open Sign.Tests (pos note)

def fact (e : Evidence) : Act := {notice with cause:=e}
def issue (a : Act) (i := Inference.indication) (p := Evidence.no)
    (r := Reading.both) (d := TimeRule.separate) :=
  result a final (pos 10) d i r .distinct p
def allowed (a : Act) := (path .indication a final (pos 10) .both .distinct).map Prod.snd

theorem readings :
    allowed (fact .yes)=[false] ∧ allowed (fact .no)=[true] ∧
    allowed (fact .unknown)=[true,false] ∧ allowed (fact .conflict)=[] ∧
    issue (fact .yes)=.no ∧ issue (fact .no)=.yes ∧
    issue (fact .unknown)=.unknown ∧ issue (fact .conflict)=.conflict ∧
    issue (fact .unknown) .automatic=.no ∧
    issue (fact .unknown) .indication .yes=.no ∧
    issue (fact .unknown) .indication .unknown=.unknown ∧
    issue (fact .unknown) .indication .no .economic=.no ∧
    issue (fact .no) .indication .yes=.no ∧
    issue (fact .no) .indication .unknown=.unknown ∧
    issue (fact .no) .indication .conflict=.conflict ∧
    issue silence=.yes ∧ issue silence .automatic=.no := by
  repeat' first | apply And.intro | rfl

def atPos (n : Nat) : Act :=
  {notice with notice:=some {letter with time:=pos n,what:={note with received:=pos n}}}
def simultaneous (a : Act) := issue a .indication .no .both .simultaneous

theorem time :
    Sign.documented (question (atPos 2)) (pos 10)=true ∧
    action (atPos 2) final (pos 10) .separate=false ∧
    action (atPos 2) final (pos 10) .simultaneous=true ∧
    issue (atPos 2)=.conflict ∧ simultaneous (atPos 2)=.no ∧
    issue (atPos 1)=.conflict ∧ simultaneous (atPos 1)=.conflict ∧
    issue (atPos 3)=.conflict ∧ simultaneous (atPos 3)=.conflict ∧
    issue (atPos 4)=.no ∧ simultaneous (atPos 4)=.no ∧
    issue (atPos 11)=.yes ∧ simultaneous (atPos 11)=.yes ∧
    simultaneous {(atPos 2) with notice:=some {letter with time:=pos 2}}=.conflict ∧
    simultaneous {(atPos 2) with notice:=some {letter with time:=pos 2,uid:=10,what:={note with received:=pos 2}}}=.conflict := by
  repeat' first | apply And.intro | rfl

def mixed (a : Act) :=
  (variants a final (pos 10) .separate .indication .both .distinct .unknown).map
    fun z => (z.cause,z.entry.net,z.issued,z.left)

theorem grid :
    mixed (fact .unknown)=[(false,false,false,true),(false,true,false,false),
      (true,false,true,false),(true,true,true,false)] ∧
    mixed (fact .conflict)=[] ∧
    result (fact .unknown) history (pos 10) .separate .indication .economic .distinct .yes=.no ∧
    result (fact .unknown) history (pos 10) .separate .indication .economic .distinct .no=.unknown := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Ending.Options.Tests
