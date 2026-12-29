import Dogma.SecondaryAttendance
import Dogma.SecondaryNoticeTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace Dogma.Secondary.Triangle.Notice.Attendance
open Means.Instant

def changed (x : Claim) (e : Facts) (b : Choice) (v : View) (k : Dogma.Evidence) :=
  {x with file:={x.file with facts:=e},branch:=b,law:=v,complete:=k}

theorem separateQuestions (x : Claim) (p : Payment) (a : File) (c : Moment)
    (e : Facts) (b : Choice) (v : View) (k : Dogma.Evidence) (h : Warning.Horizon) :
    atCut (changed x e b v k) a c=atCut x a c ∧
    acts h {p with x:=changed p.x e b v k} a=acts h p a := by
  exact ⟨rfl,rfl⟩

namespace Tests
open Triangle.Tests (full claim)
open Notice.Tests (notified prompt without joinAt writ warn)
open Test
def uncertain : Payment := {full with x:=claim (item 0 {facts with otherRight:=.unknown}) 100}
def tooMuch : Payment := {full with x:=claim (item 0 noOther) 101}
def availableFunds : Payment := {full with x:=claim (item 100 noOther) 100}
def alter (v : Presentation.Wording) :=
  {full with x:={full.x with demand:={full.x.demand with what:=v}}}
def late : File := {notified with suit:=some {writ with time:=⟨9,6⟩}}
def later : File := {late with joins:=[{joinAt 7 with time:=⟨10,1⟩}]}

theorem doubtful :
    externalAnswer uncertain.x=some (.assessed .unknown) ∧ consequence uncertain=none ∧
    progress uncertain.x prompt ⟨9,4⟩=none ∧ completed .paid uncertain prompt=none ∧
    atCut uncertain.x prompt ⟨9,4⟩=some ⟨true,true,true⟩ ∧
    acts .paid uncertain prompt=some true ∧ acts .paid uncertain {prompt with joins:=[]}=some false ∧
    acts .paid uncertain without=some false ∧
    acts .paid uncertain {prompt with complete:=.unknown}=none ∧
    acts .paid uncertain {notified with letters:=[warn 6]}=some false ∧
    externalAnswer availableFunds.x=some (.assessed .no) ∧ acts .paid availableFunds prompt=some true ∧
    externalAnswer tooMuch.x=some (.assessed .no) ∧ acts .paid tooMuch notified=some true ∧
    acts .paid tooMuch prompt=none ∧
    acts .paid (alter {full.x.demand.what with sender:=2}) notified=none ∧
    acts .paid (alter {full.x.demand.what with debt:=9}) notified=none ∧
    acts .paid (alter {full.x.demand.what with against:=5}) notified=none ∧
    acts .paid (alter {full.x.demand.what with amount:=0}) notified=none := by
  repeat' first | apply And.intro | rfl

theorem suitAfter :
    acts .paid uncertain late=some true ∧ acts .review uncertain late=some false ∧
    acts .review uncertain later=some true ∧
    acts .review {uncertain with cut:=⟨10,0⟩} later=some false ∧
    acts .review {uncertain with cut:=⟨9,5⟩} later=some true ∧
    acts .review uncertain {later with joins:=[joinAt 4]}=none ∧
    acts .review uncertain {later with joins:=[joinAt 3]}=some false ∧
    acts .paid uncertain {late with suit:=some {writ with time:=⟨9,5⟩}}=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Secondary.Triangle.Notice.Attendance
