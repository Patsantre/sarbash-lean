import Dogma.NoticeAcceptance
import Dogma.NoticeActPiecesTests



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
namespace Dogma.Repeat.NoticeService.ByAct.Crossing.Trial
open NoticeService.Tests (t empty box quote author)
open NoticeThing (Transfer Mail)
open InRight.Trial (signal)
open Pieces.Examples (splitAct p1)
def file (j : Nat) : Transfer :=
  let x := splitAct
  {x with record:={x.record with order:={x.record.order with due:=t j}}}
def part (i : Nat) :=
  {p1 with reply:={p1.reply with time:=t i}}
def posted := signal (file 12) 13 15
def full := box [posted]
def results (v : Accepted.Completion.Scope) (x : Transfer) (p : Parts.Part)
    (s := full) (consent := Evidence.yes) :=
  (inspect v consent x [p] s).map fun y =>
    (y.state,y.duty.map (·.since.pos),y.observed.length,
      y.mail.map fun r => r.mail.map fun e => e.1.message.sent.time.pos)
def outcome (v : Accepted.Completion.Scope) (due i : Nat) :=
  results v (file due) (part i)

theorem crossed :
    Pieces.inspect quote .yes (file 12) [part 11] full = [] ∧
    outcome quote 12 11 = [(.ended,some 12,1,some [13])] ∧
    outcome author 12 11 = outcome quote 12 11 ∧
    outcome .delivery 12 11 = [(.ended,some 10,1,some [13])] ∧
    outcome quote 12 9 = outcome quote 12 11 ∧
    Pieces.inspect quote .yes (file 12) [part 9] full =
      inspect quote .yes (file 12) [part 9] full ∧
    outcome quote 12 12 = outcome quote 12 11 ∧
    outcome quote 12 13 = [] ∧ outcome quote 14 14 = [(.ended,some 14,1,some [])] ∧
    outcome .delivery 14 14 = outcome .delivery 12 11 := by
  repeat' first | apply And.intro | rfl

def endBefore := {(file 14) with stopped:=some (t 13)}
theorem whenSeen :
    results quote (file 14) (part 14) (empty 13) = [] ∧
    results .delivery (file 14) (part 14) (empty 13) = [] ∧
    results quote (file 12) (part 11) (empty 11) = [(.noConclusion,none,0,none)] ∧
    results quote (file 12) (part 11) (empty 12) = [(.ended,some 12,0,some [])] ∧
    results quote endBefore (part 14) = [(.ended,none,1,none)] ∧
    results .delivery endBefore (part 14) = [(.ended,some 10,1,some [13])] := by
  repeat' first | apply And.intro | rfl

def change (who uid event : Nat) :=
  let p := part 11
  {p with reply:={p.reply with uid:=uid,what:={p.reply.what with byWhom:=who,forEvent:=event}}}
theorem individual :
    results quote (file 12) (change 20 59 60) = [(.ended,some 12,1,some [13])] ∧
    results quote (file 12) (change 21 59 60) = [] ∧
    results quote (file 12) (change 20 59 61) = [] ∧
    results quote (file 12) (change 20 62 60) = [] ∧
    results quote (file 12) (part 11) full .no = [] ∧
    results quote (file 12) (part 11) full .unknown = [] ∧
    results quote (file 12) (part 8) = [] := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Grounds quote .yes (file 14) [part 14] full.asOf ⟨(file 14).notice,t 14⟩ ∧
    (∃ y∈inspect quote .yes (file 14) [part 14] full,
      y.duty=some ⟨(file 14).notice,t 14⟩ ∧
      y.mail=some (NoticeThing.report (file 14).notice (box []))) := by
  have h : ∃ y∈inspect quote .yes (file 14) [part 14] full,
      y.duty=some ⟨(file 14).notice,t 14⟩ ∧
      y.mail=some (NoticeThing.report (file 14).notice (box [])) :=
    ⟨answer quote (file 14) [part 14] full .ended,List.mem_cons_self ..,rfl,rfl⟩
  exact ⟨((mail_iff ..).mp h).1,h⟩

end Dogma.Repeat.NoticeService.ByAct.Crossing.Trial
