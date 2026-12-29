import Dogma.ActiveCompletion
import Dogma.ActiveLettersTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Plural.Active.Mail.Tests
open Trials

def payment (n := 100) := wire 8 21 n 8 1
def lateMail (p : Packet) (n := 100) (es : List Wire := []) (u := Effect.fixed)
    (w := Priority.all) (v := DemandTime.Clock.receipt) :=
  consider v u w base (day 11) [p] (payment n::es)
def extra (n : Nat) := wire 9 21 n 11 5

theorem latePayment :
    lateMail missing=some ⟨0,[(21,100)],0⟩ ∧
    lateMail missing 100 [extra 17]=some ⟨0,[(21,100)],17⟩ ∧
    lateMail missing 100 [extra 17] .acceptance .first=lateMail missing 100 [extra 17] ∧
    lateMail missing 100 [extra 17] .fixed .first=lateMail missing 100 [extra 17] ∧
    lateMail (ask 20 1 4 (some 4))=lateMail missing ∧
    lateMail (ask 21 1 4 (some 5))=lateMail missing ∧
    lateMail {missing with notice:={missing.notice with what:=⟨7,20,10,some ⟨11,1⟩⟩},delivery:=.yes}
      =lateMail missing ∧
    lateMail {missing with delivery:=.no,untilDate:=day 11}=lateMail missing ∧
    lateMail {missing with delivery:=.conflict}=none ∧
    lateMail (ask 20 8 4 none .unknown)=none ∧
    lateMail (ask 20 1 4 (some 3))=none ∧
    lateMail (ask 20 1 4 none .unknown) 99 [extra 1]=none ∧
    lateMail (ask 20 1 4 (some 4)) 99 [extra 1]=some ⟨1,[(21,99)],1⟩ ∧
    lateMail {missing with delivery:=.no,untilDate:=day 11} 99 [extra 1]=
      some ⟨0,[(21,1),(21,99)],0⟩ := by
  repeat' first | apply And.intro | rfl

def firstNotice (p i s r : Nat) : Packet :=
  ⟨⟨i,17,⟨s,0⟩,⟨7,p,10,some ⟨r,0⟩⟩⟩,.yes,day 11⟩
def two (v : DemandTime.Clock) (w := Priority.first) :=
  consider v .fixed w base (day 11) [firstNotice 20 1 6 9,firstNotice 21 2 7 8]
    [wire 3 21 100 10 5]

theorem oppositeOrder :
    two .receipt=some ⟨0,[(21,100)],0⟩ ∧
    two .presentation=some ⟨100,[],100⟩ ∧
    two .receipt .all=none ∧ two .presentation .all=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Active.Mail.Tests
