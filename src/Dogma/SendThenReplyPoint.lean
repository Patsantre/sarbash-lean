import Dogma.SendThenReplyTests



set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000

namespace Dogma.SendThenReply.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open Assumption.Protection.Backup.Tests
open Life.Surety

def shiftNotice (pos : Nat) : Papers :=
  {dossier [msg 5 2] with course := deliveredAt route ⟨5,pos⟩}

theorem swapNotice :
    cover receivedReach ⟨9,0⟩ (shiftNotice 1) (reach ⟨5,3⟩) = yes ∧
    cover receivedReach ⟨9,0⟩ (shiftNotice 2) (reach ⟨5,3⟩) = no ∧
    cover receivedReach ⟨9,0⟩ (shiftNotice 3) (reach ⟨5,3⟩) = no ∧
    cover sentReach ⟨9,0⟩ (shiftNotice 1) (reach ⟨5,3⟩) = yes ∧
    cover sentReach ⟨9,0⟩ (shiftNotice 3) (reach ⟨5,3⟩) = yes ∧
    cover sentReach ⟨9,0⟩ (shiftNotice 1) (reach ⟨6,0⟩) = no ∧
    cover receivedReach ⟨9,0⟩ (shiftNotice 1) (reach ⟨6,0⟩) = yes := by
  repeat' first | apply And.intro | rfl

def firstOnly : Receipts := fun a =>
  if a.body.day == 4 then reach ⟨5,0⟩ 1 a else .unknown

theorem sufficient :
    cover sentReach ⟨9,0⟩ (dossier [msg 4 3, msg 5 4]) firstOnly = yes ∧
    cover sentReach ⟨9,0⟩ (dossier [msg 5 4, msg 4 3]) firstOnly = yes ∧
    cover sentReach ⟨9,0⟩ (dossier [msg 5 4]) firstOnly = none ∧
    cover receivedReach ⟨9,0⟩ (dossier [msg 5 4, msg 4 3]) firstOnly = none ∧
    cover receivedReach ⟨9,0⟩ (dossier [msg 4 3]) firstOnly = no := by
  repeat' first | apply And.intro | rfl

end Dogma.SendThenReply.Tests
