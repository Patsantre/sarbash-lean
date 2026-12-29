import Dogma.ReplyAmount
import Dogma.SecondaryPrefixTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
namespace Dogma.Secondary.Correspondence.Tests
open Means.Instant Means.Instant.Presentation Test
open Dogma.Secondary.Trials (call last cut reply basic due)

def note (n : Nat) (k:=6) (r:Moment:=⟨6,3⟩) (s:Moment:=⟨6,2⟩) : Answer :=
  {reply n (some r) with uid:=k,time:=s}
def series (n : Nat) (t:=cut) (es:=[note 100]) (k:=0) : Series :=
  ⟨{item k noOther 0 with bank:=bank k t},es,{send n with time:=t},.yes⟩
def q (a : Series) (s:=Start.primary) (w:=Clock.receipt) := question s {} w a
def dueNow (a : Series) (s:=Start.primary) (w:=Clock.receipt) := preliminary s w a
def later := series 100
def atReply := series 1 ⟨6,3⟩
def both := series 38 cut [note 37,note 24 7 ⟨6,4⟩ ⟨6,3⟩]
def previous (n : Nat) (r : Option Moment) :=
  let t := series 100 cut []
  {t with file:={t.file with history:=⟨call,some {reply n r with time:=⟨4,3⟩}⟩}}
def formed := {later with file:={later.file with relation:={basic 100 with opened:=⟨2,2⟩}}}
def receivedLater := previous 0 (some ⟨6,6⟩)
def cash (k p : Nat) : Series := {series k with file:={later.file with entries:=[paid false p 71 ⟨6,4⟩]}}
def originalClaim := {later with file:={later.file with history:=⟨call,none⟩}}

theorem sequence :
    dueNow (series 1 ⟨6,1⟩)=some 0 ∧ q (series 1 ⟨6,1⟩)=some .no ∧
    dueNow atReply=none ∧
    dueNow later=some 100 ∧ q later=some .yes ∧
    dueNow (series 1 cut [])=some 0 ∧ q (series 1 cut [])=some .no ∧
    dueNow (series 37 cut [note 37])=some 37 ∧ q (series 37 cut [note 37])=some .yes ∧
    q (series 38 cut [note 37])=some .no ∧
    q (series 38 cut [note 37 6 ⟨6,3⟩ ⟨6,2⟩,note 24 7 ⟨6,4⟩ ⟨6,4⟩])=some .no ∧
    q originalClaim=some .yes ∧
    dueNow receivedLater=some 100 ∧ dueNow receivedLater .primary .dispatch=some 0 ∧
    q receivedLater=some .yes ∧ q receivedLater .primary .dispatch=some .no ∧
    q (previous 0 none)=some .yes ∧ q (previous 100 (some last))=some .yes ∧
    q (previous 0 (some last))=some .no := by
  repeat' first | apply And.intro | rfl

theorem balance :
    dueNow (cash 41 60)=some 100 ∧ q (cash 40 60)=some .yes ∧ q (cash 41 60)=some .no ∧
    q (series 1 cut [note 100] 100)=some .no ∧
    q (series 40 cut [note 100] 60)=some .yes ∧ q (series 41 cut [note 100] 60)=some .no ∧
    q {later with file:={later.file with facts:=facts}}=some .no ∧
    q {later with file:={later.file with relation:={basic 100 with bound:=99}}}=some .no ∧
    q {later with complete:=.unknown}=none ∧ q {later with complete:=.conflict}=none ∧
    q formed=none ∧ q formed .additional=some .yes ∧
    q {later with file:={later.file with relation:={basic 100 with opened:=⟨6,6⟩}}} .additional=none := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    q (series 1 cut [note 100 5])=none ∧ q (series 1 cut [note 100 8])=none ∧
    q (series 1 cut [note 100 3])=none ∧ q (series 1 cut [note 101])=none ∧
    q (series 1 cut [{note 100 with deal:=18}])=none ∧
    q (series 1 cut [{note 100 with what:={(note 100).what with recipient:=3}}])=none ∧
    q (series 1 cut [{note 100 with what:={(note 100).what with toId:=4}}])=none ∧
    q (series 1 cut [note 100 6 ⟨6,0⟩])=none ∧
    q (series 1 cut [note 100 6 ⟨6,7⟩])=some .no ∧
    q (series 1 cut [note 100 6 ⟨6,8⟩ ⟨6,7⟩])=some .no ∧
    q {cash 40 60 with more:=[note 100 71]}=none ∧
    q (series 1 cut [note 100,note 100])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Correspondence.Tests
