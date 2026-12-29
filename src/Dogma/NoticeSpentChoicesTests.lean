import Dogma.NoticeSpentChoices
import Dogma.NoticeSpentTests
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option autoImplicit false

namespace Dogma.SuretyNoticePart.Funded.Terms.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Assumption.Protection.Backup.Tests SendThenReply.Tests
open Funding.Cases (pay standard book)

def exampleFile (n : Nat) (delivery : Moment) (responses := [msg 4 3]) (cut : Moment := ⟨9,0⟩) : History :=
  let f : File := {third personal with record := Assumption.Defence.Tests.file .release 100, atTime := cut}
  ⟨book f [pay n 18 1], {papers responses with course := deliveredAt announced delivery},
    reach ⟨5,3⟩, .unknown⟩

def empty := exampleFile 3 ⟨5,2⟩ []
def rows (h : History) (past : Bool) (r := sentAct) :=
  choices h standard .fixed r .byPerson past
def readout (h : History) (past : Bool) (r := sentAct) :=
  (rows h past r).map (fun v => v.map Prod.snd)
def pos : Point := ⟨⟨2,0⟩,false,false,97,70⟩
def ended : Option (Outcome × Backup.Answer) :=
  some (⟨pos,.resolved .gone⟩,⟨some false,some false,some 0⟩)
def pending : Option (Outcome × Backup.Answer) :=
  some (⟨pos,.resolved .waiting⟩,⟨some false,none,none⟩)

theorem noAnswerYet :
    decideCase empty standard .fixed sentAct .byPerson =
      some (⟨pos,.needTerm⟩,⟨some false,none,none⟩) ∧
    rows empty true = [ended,ended,ended,ended,ended,ended] ∧
    rows empty false = [pending] ∧
    rows (empty.withTerm (some 5)) true = [ended] ∧
    rows (empty.withTerm (some 5)) false = [] ∧
    rows (empty.withTerm (some 6)) true = [] ∧
    rows (empty.withTerm (some 6)) false = [pending] := by
  repeat' first | apply And.intro | rfl

def early := exampleFile 3 ⟨4,2⟩
def sameMoment := exampleFile 3 ⟨4,3⟩
def late := exampleFile 3 ⟨5,2⟩



theorem separate :
    readout late true = [yes 67,yes 67,yes 67,yes 67,yes 67,no] ∧
    readout late true sentReach = [yes 67,yes 67,yes 67,yes 67,no,no] ∧
    readout early true receivedAct = [yes 67,yes 67,yes 67,yes 67,yes 67] ∧
    readout sameMoment true receivedAct = [no,no,no,no,no] ∧
    readout late true receivedAct = [no,no,no,no] ∧
    readout (exampleFile 1 ⟨5,2⟩) true = [yes 69,yes 69,yes 69,yes 69,yes 69,no] ∧
    readout late false = [yes 67] ∧
    readout (exampleFile 3 ⟨3,0⟩) false = [none] := by
  repeat' first | apply And.intro | rfl

theorem oldLoss :
    (∀ q y, (true,some ⟨q,y⟩) ∉ alternatives .fixed sentAct empty) ∧
    (5,ended) ∈ trials empty standard .fixed sentAct .byPerson true ∧
    (6,pending) ∈ trials empty standard .fixed sentAct .byPerson false := by
  refine ⟨?_,List.Mem.head _,List.Mem.head _⟩
  intro q y has
  have u := (check_iff ..).mpr ((alternatives_iff ..).mp has).1
  have miss : SuretyNoticePart.check empty = none := rfl
  rw [miss] at u
  contradiction
end Dogma.SuretyNoticePart.Funded.Terms.Tests
