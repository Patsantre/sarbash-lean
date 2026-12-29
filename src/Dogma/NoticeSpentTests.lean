import Dogma.NoticeSpentStable
import Dogma.AssumedSuretyFundsTests
import Dogma.SendThenReplyTests

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption
open Assumption.Protection.Backup.Tests SendThenReply.Tests
open Funding.Cases (pay standard book)

def before : Moment := ⟨4,2⟩
def after : Moment := ⟨5,2⟩
def sample (ls : List Funding.Cases.Row) (t : Moment) (f := file70) : History :=
  ⟨book f ls,{paper with course:=deliveredAt route t},reach ⟨5,3⟩,.established⟩
def coverAt (h : History) (r := sentAct) (p := standard) :=
  (decideCase h p .fixed r .byPerson).map Prod.snd
def bySurety (n : Nat) (t : Moment) (f := file70) := sample [pay n 18 1] t f
def byOld (n : Nat) :=
  sample [⟨21,18,⟨1,1⟩,.external ⟨6,1,8,n,.principal⟩⟩] after (third personal)

theorem original :
    run .fixed sentAct (bySurety 1 after (third personal))=none ∧
    Funding.assess (context (bySurety 1 after (third personal)) standard .fixed sentAct .byPerson)=no ∧
    coverAt (bySurety 1 after (third personal))=yes 69 ∧
    coverAt (bySurety 1 before (third personal))=yes 69 ∧
    coverAt (bySurety 1 after (third personal)) receivedAct=no ∧
    coverAt (bySurety 1 before (third personal)) receivedAct=yes 69 := by
  repeat' first | apply And.intro | rfl

theorem portions :
    coverAt (bySurety 1 after)=yes 69 ∧ coverAt (bySurety 1 before)=yes 69 ∧
    coverAt (bySurety 3 after)=yes 67 ∧ coverAt (bySurety 3 before)=yes 67 ∧
    coverAt (bySurety 3 after) receivedAct=no ∧
    coverAt (bySurety 3 before) receivedAct=yes 67 ∧
    coverAt (bySurety 3 before) receivedReach=yes 67 ∧
    coverAt (bySurety 3 after) receivedReach=no ∧
    coverAt (bySurety 3 after) sentReach=yes 67 ∧
    coverAt (sample [pay 1 18 1,pay 2 19 1 9 10 6 2] after)=yes 67 := by
  repeat' first | apply And.intro | rfl

theorem sameDebt :
    point (byOld 3).file=some ⟨⟨2,0⟩,false,false,97,70⟩ ∧
    point (bySurety 3 after (third personal)).file=some ⟨⟨2,0⟩,false,false,97,70⟩ ∧
    coverAt (byOld 3)=yes 70 ∧ coverAt (bySurety 3 after (third personal))=yes 67 ∧
    coverAt (bySurety 3 after (third personal)) sentAct {standard with paidElsewhere:=4}=yes 63 := by
  repeat' first | apply And.intro | rfl

theorem limits :
    coverAt (sample [pay 3 18 1 9 11] after)=none ∧
    coverAt (sample [pay 3 18 1 9 10 7] after)=none ∧
    coverAt (sample [pay 3 18 7 9 10 7] after)=none ∧
    coverAt (bySurety 1 ⟨3,0⟩)=none ∧
    coverAt (bySurety 3 after) sentAct {standard with verified:=.unknown}=none ∧
    (decideCase ((bySurety 3 after).withTerm none) standard .fixed sentAct .byPerson).map
      Prod.fst=some ⟨⟨⟨2,0⟩,false,false,67,67⟩,.needTerm⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.SuretyNoticePart.Funded.Tests
