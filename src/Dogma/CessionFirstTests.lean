import Dogma.CessionFirstDelivery
import Dogma.CessionFictionTests
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 10000
namespace Dogma.Cession.Bank.Whole.Duplicate
open Cession.Trials Mail.Trials Bank.Tests
def early := letter m 3 9 1
def copy := letter m 3 9 2
def oldAccount (ls : List Mail.Letter) (owner := 110) (q := 100) :=
  let i := {remit with amount:=q,number:=110}
  let p := {booking with amount:=q,number:=owner}
  let b := inbox ls
  let z := examine (assignment q) i p endDay tariff .paragraph b
  let a := review (assignment q) i p endDay tariff .paragraph b
  ((z.bind Bank.Report.statement).map Mail.ReceiptLine.credited,
    (a.bind Report.options).map Range.effective)
def throughAll (ls : List Mail.Letter) :=
  let i := {remit with amount:=100,number:=110}
  let p := {booking with amount:=100,number:=110}
  (oldAccount ls,((Transit.statement (assignment 100) i p endDay .yes ls).bind Prod.snd).map Range.effective,
    (Mail.Fiction.Trial.result ls).map (fun y => y.2.2.1),
    (firstPaid ls).map (fun y => y.2.2.2.2.1))

theorem compare :
    throughAll [early,copy] = ((some 0,some 0),some 0,some 0,some 0) ∧
    throughAll [early] = throughAll [early,copy] ∧
    throughAll [copy,early] = throughAll [early] ∧
    throughAll [copy] = ((none,none),none,none,none) ∧
    throughAll [copy,copy] = throughAll [copy] ∧
    throughAll [copy,{early with addressed:=7}] = throughAll [copy] ∧
    throughAll [{early with sent:=⟨9,2⟩},copy] = throughAll [copy] ∧
    throughAll [] = ((some 100,some 100),some 100,some 100,some 100) ∧
    oldAccount [early,copy] 110 40 = (some 0,some 40) ∧
    oldAccount [copy] 120 40 = (some 40,some 40) := by
  repeat' first | apply And.intro | rfl

theorem several :
    actual [y,x,latest 1,latest 2] = some (8,8,100,0,0,40) ∧
    actual [latest 2,y,latest 1,x] = actual [y,x,latest 1] ∧
    actual [y,x,latest 2] = none ∧
    actual [y,x,latest 2] 8 = some (8,8,60,40,0,0) ∧
    actual [{y with sent:=⟨8,3⟩},x,latest 1] 8 = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Whole.Duplicate
