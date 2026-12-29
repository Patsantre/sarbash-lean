import Dogma.SuretyNoticePartTerm
import Dogma.SendThenReplyTests

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000
namespace Dogma.SuretyNoticePart.Tests
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open Assumption.Protection.Backup.Tests SendThenReply SendThenReply.Tests
open Life.Surety




def noticeAt (t : Moment) (rs : List Exact.Answer) : Papers :=
  {papers rs with course := deliveredAt announced t}

def first := noticeAt ⟨4,2⟩ [msg 4 3]
def second := noticeAt ⟨5,2⟩ [msg 4 3]

theorem replay :
    point (third personal) = some ⟨⟨2,0⟩,false,false,100,70⟩ ∧
    surety .fixed .dispatch .byPerson (third personal) first = yes ∧
    surety .fixed .dispatch .byPerson (third personal) second = no ∧
    review .fixed sentAct .byPerson (third personal) second unreported = yes ∧
    review .fixed sentReach .byPerson (third personal) second (reach ⟨4,4⟩) = yes ∧
    review .fixed receivedAct .byPerson (third personal) second unreported = no ∧
    Daily.outcome route 7 4 6 9 = .continues := by
  repeat' first | apply And.intro | rfl


theorem move_reply_only :
    review .fixed sentReach .byPerson (third personal) second (reach ⟨6,0⟩) = no ∧
    review .fixed sentAct .byPerson (third personal) second (reach ⟨6,0⟩) = yes := by
  exact ⟨rfl,rfl⟩



def paid (who := 6) (n := 1) : File :=
  {file70 with record := {file70.record with
    journal := [⟨21,38,⟨1,1⟩,.external ⟨who,1,8,n,.principal⟩⟩]}}

def base : History := ⟨paid,first,reach ⟨5,3⟩,.established⟩
def moved : History := base.serve ⟨5,2⟩
def account (n := 69) : Point := ⟨⟨2,0⟩,false,false,n,min n 70⟩
def answerAt (r : Rule) (h : History) := run .fixed r h
def protection (r : Rule) (h : History) :=
  (answerAt r h).map (fun o => o.cover .byPerson)

theorem actual_entry :
    paid.record.debt.claim.quantity = 70 ∧
    point file70 = some (account 70) ∧
    point paid = some account ∧ point (paid 6 2) = some (account 68) ∧
    point (paid 7) = none ∧
    point {paid with atTime := ⟨1,9⟩} = none ∧
    point {paid with atTime := ⟨2,0⟩} = some account ∧
    moved.papers.course = second.course := by
  repeat' first | apply And.intro | rfl

theorem four_readings :
    answerAt sentAct base = some ⟨account,.resolved .stays⟩ ∧
    answerAt sentAct moved = some ⟨account,.resolved .stays⟩ ∧
    answerAt receivedAct base = some ⟨account,.resolved .stays⟩ ∧
    answerAt receivedAct moved = some ⟨account,.resolved .gone⟩ ∧
    answerAt sentReach base = some ⟨account,.resolved .stays⟩ ∧
    answerAt sentReach moved = some ⟨account,.resolved .stays⟩ ∧
    answerAt receivedReach base = some ⟨account,.resolved .stays⟩ ∧
    answerAt receivedReach moved = some ⟨account,.resolved .gone⟩ := by
  repeat' first | apply And.intro | rfl

theorem capital :
    protection sentAct {base with file := file70} = yes 70 ∧
    protection sentAct base = yes 69 ∧ protection sentAct moved = yes 69 ∧
    protection receivedAct base = yes 69 ∧ protection receivedAct moved = no ∧
    protection sentReach base = yes 69 ∧ protection sentReach moved = yes 69 ∧
    protection receivedReach base = yes 69 ∧ protection receivedReach moved = no ∧
    protection sentAct {base with file := paid 6 2} = yes 68 ∧
    protection sentAct {base with file := {paid with security :=
      {personal with instrument := {personal.instrument with principalLimit := some 50}}}} =
        yes 50 := by
  repeat' first | apply And.intro | rfl

theorem feasible :
    Domain base account ∧ Domain moved account ∧
    Reason .fixed sentAct moved (.resolved .stays) ∧
    Reason .fixed receivedAct moved (.resolved .gone) := by
  exact ⟨(check_iff ..).mp rfl,(check_iff ..).mp rfl,
    ((run_iff ..).mp four_readings.2.1).2,((run_iff ..).mp four_readings.2.2.2.1).2⟩

def atCut (h : History) (t : Moment) : History :=
  {h with file := {h.file with atTime := t}}

def acts (h : History) (rs : List Exact.Answer) : History :=
  {h with papers := {h.papers with later := rs}}

def silent := acts moved []
def unknown := base.withTerm none
def initial : History := {unknown with papers := {first with early := [linked], later := []}}

theorem unknown_cases :
    answerAt sentAct unknown = some ⟨account,.needTerm⟩ ∧
    answerAt receivedReach (moved.withTerm none) = some ⟨account,.needTerm⟩ ∧
    answerAt sentReach (silent.withTerm none) = some ⟨account,.needTerm⟩ ∧
    answerAt sentAct (base.withTerm (some 0)) = some ⟨account,.resolved .gone⟩ ∧
    answerAt sentAct (base.withTerm (some 1)) = some ⟨account,.resolved .stays⟩ ∧
    answerAt sentReach (base.withTerm (some 1)) = some ⟨account,.resolved .gone⟩ ∧
    answerAt sentReach (base.withTerm (some 2)) = some ⟨account,.resolved .stays⟩ ∧
    run .fixed sentAct initial = some ⟨account,.needTerm⟩ ∧
    run .moving sentAct initial = some ⟨account,.resolved .stays⟩ := by
  repeat' first | apply And.intro | rfl



theorem compatible_lengths :
    (true,some ⟨account,.resolved .gone⟩) ∈ alternatives .fixed sentReach unknown ∧
    (true,some ⟨account,.resolved .stays⟩) ∈ alternatives .fixed sentReach unknown ∧
    (false,some ⟨account,.resolved .stays⟩) ∈ alternatives .fixed sentReach unknown ∧
    (true,some ⟨account,.resolved .gone⟩) ∈ alternatives .fixed sentAct (silent.withTerm none) ∧
    (true,some ⟨account,.resolved .waiting⟩) ∉ alternatives .fixed sentAct (silent.withTerm none) ∧
    (false,some ⟨account,.resolved .waiting⟩) ∈ alternatives .fixed sentAct (silent.withTerm none) := by
  decide

theorem cut_and_expiry :
    answerAt sentAct (atCut base ⟨1,9⟩) = none ∧
    answerAt sentAct (atCut base ⟨2,0⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt sentAct (atCut base ⟨4,2⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt sentAct (atCut base ⟨4,3⟩) = some ⟨account,.resolved .stays⟩ ∧
    answerAt sentReach (atCut base ⟨5,2⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt sentReach (atCut base ⟨5,3⟩) = some ⟨account,.resolved .stays⟩ ∧
    answerAt sentAct (atCut silent ⟨5,99⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt sentAct (atCut silent ⟨6,0⟩) = some ⟨account,.resolved .gone⟩ ∧
    answerAt receivedAct (atCut silent ⟨6,0⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt receivedAct (atCut silent ⟨7,99⟩) = some ⟨account,.resolved .waiting⟩ ∧
    answerAt receivedAct (atCut silent ⟨8,0⟩) = some ⟨account,.resolved .gone⟩ := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    answerAt sentReach {base with receipts := unreported} = some ⟨account,.needReceipt⟩ ∧
    answerAt sentAct {base with receipts := unreported} = some ⟨account,.resolved .stays⟩ ∧
    answerAt receivedReach {moved with receipts := unreported} = some ⟨account,.resolved .gone⟩ ∧
    protection sentReach {base with receipts := fun _ => .absent} = no ∧
    protection sentReach {base with receipts := reach ⟨5,3⟩ 6} = no ∧
    protection sentAct {base with receipts := reach ⟨4,2⟩} = none ∧
    protection sentAct (base.serve ⟨3,0⟩) = none ∧
    protection sentAct {base with papers := {first with complete := .unknown}} = none ∧
    protection sentAct {base with papers := {first with ref := {first.ref with version := 5}}} = none ∧
    protection sentAct {base with papers := {first with course :=
      {first.course with transfer := ⟨2,1⟩}}} = none ∧
    protection sentAct (acts base [msg 4 3 false]) = no ∧
    protection sentAct (acts base [msg 4 3 true (some [8])]) = no := by
  repeat' first | apply And.intro | rfl



def lateAct : History := {acts base [msg 7 1] with receipts := reach ⟨7,2⟩}

theorem counterexamples :
    protection receivedAct (base.serve ⟨4,3⟩) = no ∧
    protection receivedAct (base.serve ⟨4,2⟩) = yes 69 ∧
    protection sentAct (base.serve ⟨4,3⟩) = yes 69 ∧
    protection receivedReach lateAct = no ∧
    protection receivedReach (lateAct.serve ⟨5,2⟩) = yes 69 ∧
    protection sentReach (lateAct.serve ⟨5,2⟩) = no ∧
    protection receivedAct (atCut (acts base []) ⟨7,0⟩) = no ∧
    protection receivedAct (atCut silent ⟨7,0⟩) = waiting ∧
    protection sentReach {base with receipts := reach ⟨6,0⟩} = no ∧
    protection receivedReach {base with receipts := reach ⟨6,0⟩} = yes 69 := by
  repeat' first | apply And.intro | rfl


def book (t : Moment) :=
  (Backup.current {paid with atTime := t}).toOption.map fun z =>
    (z.1.account.received,z.1.account.remaining,z.2.effective)

theorem before_transfer :
    book ⟨1,0⟩ = some (0,70,none) ∧ book ⟨1,1⟩ = some (1,69,none) ∧
    book ⟨2,0⟩ = some (1,69,some ⟨2,0⟩) ∧ book ⟨9,0⟩ = some (1,69,some ⟨2,0⟩) := by
  repeat' first | apply And.intro | rfl



theorem all_deliveries (t : Moment) (ord : (Moment.mk 3 1).through t = true) :
    answerAt sentReach (base.serve t) = some ⟨account,.resolved .stays⟩ ∧
    (answerAt receivedReach (base.serve t) = some ⟨account,.resolved .stays⟩ ↔
      t.earlier ⟨4,3⟩ = true) := by
  have d := (serve_domain base account t feasible.1).mpr ord
  constructor
  · exact (SuretyNoticePart.dispatch_stable .fixed .communication base account t
      feasible.1 ord).symm.trans (by rfl)
  have prior : ¬ Prior .fixed (base.serve t) := by
    rintro ⟨b,i,_⟩
    change b ∈ ([] : List Exact.Before) at i
    simp at i
  have valid : Daily.ForNew base.course (msg 4 3) :=
    ⟨rfl,rfl,rfl,rfl,[7],rfl,by decide⟩
  rw [answerAt,run_iff,and_iff_right d]
  change Approval .fixed receivedReach (base.serve t) ↔ _
  rw [one_act_iff _ _ _ (msg 4 3) prior rfl valid rfl]
  change Window .communication base (msg 4 3) t ↔ _
  have day : 3 ≤ t.day := by
    simp only [Moment.through_iff] at ord
    omega
  refine ⟨fun x => x.1,fun u => ⟨u,?_,.inr ⟨⟨5,3⟩,rfl,rfl,?_⟩⟩⟩
  · change 4 ≤ t.day + 2
    omega
  change 5 ≤ t.day + 2
  omega

end Dogma.SuretyNoticePart.Tests
