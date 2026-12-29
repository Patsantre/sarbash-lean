import Dogma.SecondaryBatchNet
import Dogma.SecondaryBatchTests
import Dogma.SecondaryOppositionTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace Dogma.Secondary.Triangle.Batch.Answer.Tests
open Triangle.Tests (full priorForty sure)
open Batch.Tests (informed ask lot finding letter)
open Notice.Tests (prompt notified litigated without warn)
open Opposition.Tests (charge invoice)

def answered : Statement := {letter 73 4 3 71 with time:=⟨11,4⟩}
def response (p : Payment) (n : Nat) (r := some answered) (i : Option Statement := none) : Answer.Reply :=
  ⟨charge p n,i,r,⟨12,1⟩,.yes⟩
def amount (p : Payment) (a : Notice.File) (s : Answer.Reply) (d := lot) (v := Warning.Horizon.paid) :=
  (decideBill v p a d s).map (fun u =>
    (u.1.paid,u.1.extra,u.2.gross,u.2.mayObject,u.2.challenged,u.2.net))
def openBill := response full 100
def useBill (a := without) := amount full a openBill
def delayed := {lot with report:={lot.report with time:=⟨11,2⟩}}

theorem defence :
    useBill=some (100,0,100,true,30,70) ∧
    amount full without (response full 100 none)=some (100,0,100,true,0,100) ∧
    useBill notified=some (100,0,100,false,0,100) ∧ useBill prompt=useBill notified ∧
    useBill {prompt with joins:=[]}=useBill ∧ useBill {prompt with letters:=[]}=useBill ∧
    useBill (litigated 6)=useBill ∧ amount full (litigated 6) openBill lot .review=useBill notified ∧
    amount full without openBill delayed=useBill ∧
    amount full without openBill (finding {lot.report.what with defectiveOnReceipt:=.no})=none ∧
    amount full without openBill (finding {lot.report.what with defenceAtCall:=.unknown})=none ∧
    amount sure without (response sure 100)=none := by
  repeat' first | apply And.intro | rfl

def checkReply (w : Statement) := amount full without (response full 100 (some w))
def otherBill (q : Item Title) := amount full without {openBill with q:=⟨q,.yes⟩}

theorem exercise :
    checkReply {answered with time:=⟨11,0⟩}=none ∧
    checkReply {answered with time:=⟨11,1⟩}=none ∧
    checkReply {answered with time:=⟨12,1⟩}=useBill ∧
    checkReply {answered with time:=⟨12,2⟩}=none ∧
    checkReply {answered with uid:=71}=none ∧ checkReply {answered with uid:=42}=none ∧
    checkReply {answered with what:={answered.what with recipient:=1}}=none ∧
    checkReply {answered with what:={answered.what with responds:=8}}=none ∧
    checkReply {answered with what:={answered.what with report:=62}}=none ∧
    checkReply {answered with what:={answered.what with lower:=69}}=none ∧
    otherBill {invoice with what:={invoice.what with paid:=34}}=none ∧
    amount full without {openBill with complete:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

def ten := resized priorForty 10
def before := response priorForty 15 (some answered) (some ask)
theorem appliedOnce :
    amount priorForty without (response priorForty 45)=some (60,15,45,true,30,15) ∧
    amount priorForty without (response priorForty 45 none)=some (60,15,45,true,0,45) ∧
    amount priorForty without (response priorForty 60)=none ∧
    amount priorForty without before=some (60,45,15,true,0,15) ∧
    amount priorForty informed before=some (60,45,15,false,0,15) ∧
    amount priorForty without {before with q:=charge priorForty 45}=none ∧
    amount priorForty without before delayed=none ∧
    amount ten without (response ten 10)=some (10,0,10,true,0,10) ∧
    amount ten without (response ten 10 (some answered) (some ask))=some (10,0,10,true,0,10) := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Triangle.Batch.Answer.Tests
