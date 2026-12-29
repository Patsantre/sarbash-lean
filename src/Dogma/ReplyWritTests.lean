import Dogma.ReplyRecourse
import Dogma.ReplyTitleTests
import Dogma.SecondaryOppositionTests
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
namespace Dogma.Secondary.Correspondence.Settlement.Writ.Tests
open Triangle
open Triangle.Tests (full)
open Settlement.Tests (late delayed portion)
open Notice.Tests (prompt without warn joinAt notified)
open Opposition.Tests (old)

def attached (k : Nat) :=
  {notified with joins:=[{joinAt k with what:=⟨3,2,8⟩}]}
def same := {attached 3 with suit:=some (sameDocument full.x)}
def duplicate := {attached 3 with joins:=[{joinAt 3 with uid:=52,what:=⟨3,2,8⟩}]}
def test (v : Mode) (a : Notice.File) (h:=Warning.Horizon.paid) (p:=late) := attend v h p [] a

theorem warning :
    Notice.Attendance.acts .paid late prompt=none ∧
    test .ordinary prompt=some true ∧ test .ordinary notified=some true ∧
    test .suit prompt=none ∧ test .suit notified=some false ∧
    test .suit same=some true ∧ test .suit (attached 3)=some true ∧
    test .suit (attached 6)=some false ∧ test .suit (attached 6) .review=some true ∧
    test .suit (attached 5)=none ∧ test .suit duplicate=none ∧
    test .suit {(attached 3) with letters:=[]}=some false ∧
    test .suit {(attached 3) with joins:=[joinAt 3]}=some false ∧
    test .suit {(attached 3) with complete:=.unknown}=none ∧
    test .ordinary same=none ∧ test .suit same .paid full=some true ∧
    Notice.Attendance.atCut full.x same ⟨9,4⟩=none ∧
    progress .suit full.x same ⟨6,4⟩=none ∧
    progress .suit full.x same ⟨6,5⟩=some ⟨false,true,false⟩ ∧
    progress .suit full.x same ⟨9,3⟩=some ⟨false,true,true⟩ ∧
    progress .suit full.x same ⟨9,4⟩=some ⟨true,true,true⟩ := by
  repeat' first | apply And.intro | rfl

def bill (p : Payment) (n : Nat) : Bill := ⟨70,17,⟨11,7⟩,title p n⟩
def challenge (p : Payment) (n : Nat) (xs : List Step:=[]) (a:=without) (q:=bill p n)
    (m:=old) (h:=Warning.Horizon.paid) :=
  oppose .primary .receipt .suit h p [] a xs q .yes m
def first : Step := ⟨54,17,⟨11,1⟩,.ask (title late 100)⟩
def second : Step := ⟨55,17,⟨11,2⟩,.ask (title late 100)⟩
def pay (n : Nat) (id:=56) (u:=3) (k:=42) : Step :=
  ⟨id,17,⟨11,u⟩,.pay (title late 100) ⟨k,2,3,.money 1,n⟩⟩

theorem objection :
    challenge late 100=some (100,.yes) ∧ challenge late 101=none ∧
    challenge late 100 [] notified=some (100,.yes) ∧ challenge late 100 [] same=some (100,.no) ∧
    challenge late 100 [] (attached 6)=some (100,.yes) ∧
    challenge late 100 [] (attached 6) (bill late 100) old .review=some (100,.no) ∧
    challenge late 100 [] without (bill late 100) {old with heldThen:=.unknown}=some (100,.unknown) ∧
    challenge late 100 [] without (bill late 100) {old with previous:=9}=none ∧
    challenge delayed 37=some (37,.yes) ∧ challenge delayed 38=none ∧
    challenge (portion 40) 40=none ∧
    challenge late 100 [first,second]=some (100,.yes) ∧
    challenge late 100 [first,first]=none ∧
    challenge late 60 [first,second,pay 40]=some (60,.yes) ∧
    challenge late 61 [first,second,pay 40]=none ∧
    challenge late 1 [first,pay 40,pay 60 57 4]=none ∧
    challenge late 1 [first,pay 40,pay 20 56 4]=none ∧
    challenge late 1 [first,pay 40 56 3 7]=none ∧
    challenge late 1 [first,pay 40 5]=none ∧
    challenge late 1 [first,pay 40 70]=none ∧
    challenge late 1 [] without {bill late 1 with what:={title late 1 with creditor:=4}}=none ∧
    challenge late 1 [] without {bill late 1 with what:={title late 1 with paid:=44}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Correspondence.Settlement.Writ.Tests
