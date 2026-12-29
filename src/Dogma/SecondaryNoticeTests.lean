import Dogma.SecondaryNotice
import Dogma.SecondaryReturnTests
set_option autoImplicit false
set_option maxHeartbeats 6300000
namespace Dogma.Secondary.Triangle.Notice.Tests
open Dogma.Secondary.Triangle.Tests (full priorForty)
def writ : Suit := ⟨51,17,⟨8,0⟩,full.x.demand⟩
def warn (t : Nat) : Warning.DeliveryRecord := ⟨52,17,⟨9,t⟩,⟨3,2,8⟩⟩
def joinAt (t : Nat) : Warning.DeliveryRecord := ⟨53,17,⟨9,t⟩,⟨3,2,51⟩⟩
def notified : File := ⟨none,[warn 4],[],.yes⟩
def without : File := ⟨none,[],[],.yes⟩
def litigated (j : Nat) : File := ⟨some writ,[warn 4],[joinAt j],.yes⟩
def prompt := litigated 3

theorem before :
    progress full.x prompt ⟨7,1⟩=some ⟨false,false,true⟩ ∧
    progress full.x prompt ⟨8,0⟩=some ⟨false,true,false⟩ ∧
    progress full.x prompt ⟨9,3⟩=some ⟨false,true,true⟩ ∧
    progress full.x prompt ⟨9,4⟩=some ⟨true,true,true⟩ ∧
    progress full.x {without with complete:=.unknown} ⟨9,4⟩=none ∧
    completed .paid {full with cut:=⟨9,4⟩} without=none ∧
    completed .paid full without=some false ∧ completed .paid full notified=some true ∧
    completed .paid full {notified with letters:=[warn 5]}=none ∧
    completed .paid full {notified with letters:=[warn 6]}=some false ∧
    completed .paid full {notified with letters:=[{warn 4 with what:=⟨3,4,8⟩}]}=some false ∧
    completed .paid full {notified with letters:=[{warn 4 with what:=⟨3,2,3⟩}]}=some false ∧
    completed .paid full {without with complete:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem withSuit :
    completed .paid full prompt=some true ∧ completed .review full prompt=some true ∧
    completed .paid full {prompt with joins:=[]}=some false ∧
    completed .paid full {prompt with letters:=[]}=some false ∧
    completed .paid full (litigated 6)=some false ∧ completed .review full (litigated 6)=some true ∧
    completed .review {full with cut:=⟨9,5⟩} (litigated 6)=some false ∧
    completed .paid full (litigated 5)=none ∧ completed .review full (litigated 5)=none ∧
    completed .paid full {prompt with joins:=[{joinAt 3 with uid:=42}]}=none ∧
    completed .paid full {prompt with joins:=[{joinAt 3 with uid:=3}]}=none ∧
    completed .paid full {prompt with joins:=[{joinAt 3 with what:=⟨3,2,8⟩}]}=some false ∧
    completed .paid full {prompt with suit:=some {writ with what:={writ.what with uid:=5}}}=none ∧
    completed .paid priorForty prompt=none ∧ completed .paid priorForty notified=some true ∧
    completed .paid priorForty {notified with letters:=[warn 2]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Triangle.Notice.Tests
