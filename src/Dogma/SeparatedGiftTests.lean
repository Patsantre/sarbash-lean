import Dogma.SeparatedGiftRights

import Dogma.GiftLedgerTests
import Dogma.IntactReceiptTests
import Dogma.PaperTotalTests
import Dogma.TwoReturnsTests

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 45000

namespace Dogma.Repeat.GiftLedger.Separated.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual documented ready received expense spent)
open ReimbursementCost.Tests (hundred first latter)
open ReturnBeforeExpense (Note Cash journal basis table)
open GiftLedger.Tests (otherGift bothOwn)
open Inbox.Bases.SecondLook.Trials (build debit demand packet askQ)
abbrev V := FilingReview.Reading
def event := Inbox.Bases.SecondLook.Trials.pay
def sent (j pos n : Nat) (close := 40) : Cash :=
  ⟨pos,17,1,pos,j,close,1,2,n⟩
def reason (c : Cash) : Note := ⟨c,.document (if c.source=20 then 1023 else 1024)⟩
def doc20 := demand 40 20 23
def doc22 := demand 60 22 24
def bothDocs := [doc20,doc22]
def surplus (n : Nat) (v : V) (b : ReimbursementCost.Book) (xs : List Cash)
    (docs := bothDocs) (principalPaid := 135) : Dossier :=
  let i := build ([event 10 2 1 principalPaid,event 20 4 1 40,event 22 4 1 60] ++
       if n=0 then [] else [event 28 1 2 n])
    (if n=0 then [] else [debit 28 10 .refund]) docs xs
  ⟨i,b,packet [],askQ v (ids:=[20,22])⟩
def ownB := bothOwn.book
def mixB := otherGift.book
def a := sent 20 28 35
def b := sent 22 28 35 50
def lateA := sent 20 60 35
def lateB := sent 22 61 35 50
def same35 (n : Nat) (xs : List Cash) (v := FilingReview.Reading.filing1239)
    (book := mixB) := surplus n v book xs
def paperSplit := [demand 17 20 23,demand 23 20 25,doc22]
def papers (v : V) (book := mixB) := surplus 0 v book [] paperSplit 100
def pairing : ReturnBeforeExpense.PaperTotal.Pairing :=
  ⟨20,demand 17 20 23,demand 23 20 25,.addition 17,.combined⟩
def apart : GiftLedger.Facts := GiftLedger.Tests.separate
def combined := same35 35 [lateA] .receipt1238
def secondNote : Note := ⟨a,.document 1025⟩

open ReturnBeforeExpense.SurplusMap
open Inbox.Only.Cases (piece)
def prompt := sent 20 29 35
def note29 : Note := ⟨prompt,.document 1025⟩
def add := surplus 35 .filing1239 mixB [prompt] paperSplit
def addLate := surplus 35 .filing1239 mixB [lateA] paperSplit

def combining (d : Dossier) (ns : List Note := []) : Input := ⟨d,ns,.settled,.paired pairing⟩
def one (d : Dossier) : Input := ⟨d,[],.settled,.single⟩
def reportOf (i : Input) (f : Facts := apart) := Separated.read i f
def amounts (i : Input) (f : Facts := apart) :=
  (reportOf i f).conditional.map fun y =>
    (y.own,y.result.items.map fun e => (e.event.source,e.event.received,e.event.decision))
def orderFile := combining add [note29]
def ask (i : Input) := Separated.permits i apart .object
def other (n : Nat) : Inbox.Only.Part := {piece n with origin:=22}
def onTime := combining (surplus 0 .filing1239 mixB [a] paperSplit 100) [secondNote]
def directFirst := ReimbursementCost.Tests.self first
def directLast := {ReimbursementCost.Tests.self latter with
  wire:=ReimbursementCost.Tests.wire 50 60 22 2}
def bothDirect : ReimbursementCost.Book := ⟨[{hundred with holder:=2}],[],[],[directFirst,directLast]⟩
def pureCase := one (same35 35 [lateA] .receipt1238 bothDirect)
def colliding := {add with prior:={add.prior with documents:=paperSplit++[demand 1 22 50]}}
def early := sent 20 24 35
def notFiled := combining (surplus 0 .filing1239 mixB [early] paperSplit 100)
  [⟨early,.document 1025⟩]

def mainBalance : List Balance := [⟨10,35,35,0⟩]
def filed := one (same35 35 [lateA] .filing1239)
def due20 := (20,40,Outcome.due 2 1 40 5)
def due22 := (22,0,Outcome.due 2 1 60 60)
def initial20 := (20,40,Outcome.due 2 1 40 40)



theorem triggers :
    actual combined=actual filed.file ∧
    amounts (one combined)=[(mainBalance,[due20,(22,0,.pending)])] ∧
    amounts filed=[(mainBalance,[due20,due22])] ∧
    ask (one combined) [other 1]=false ∧ ask filed [other 60]=true ∧
    (reportOf (one combined)).events.map Life.Event.id=[1,2,10,20,22,28,40,50,60] := by
  repeat' first | apply And.intro | rfl

theorem filing :
    amounts (combining (papers .filing1239))=[([],[initial20,due22])] ∧
    amounts onTime=[([],[due20,due22])] ∧
    amounts orderFile=[(mainBalance,[due20,due22])] ∧
    amounts (combining addLate)=[(mainBalance,[due20,due22])] ∧
    (reportOf orderFile).events.map Life.Event.id=[1,2,10,20,22,28,29,40,50] ∧
    (reportOf orderFile).audited=true ∧ (reportOf orderFile).direct=[] := by
  repeat' first | apply And.intro | rfl

theorem twoSources :
    ask orderFile [piece 5,other 60]=true ∧
    ask orderFile [piece 5]=true ∧ ask orderFile [piece 6]=false ∧
    ask orderFile [piece 2,piece 4]=false ∧
    amounts (one (same35 36 [lateA] .receipt1238))=[] ∧
    amounts notFiled=[] ∧ amounts (combining add [])=[] ∧
    amounts (combining add [⟨prompt,.document 1023⟩])=[] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    screen combined {}=false ∧ screen combined GiftLedger.Tests.credit=false ∧
    screen (surplus 35 .filing1239 mixB [a] paperSplit) apart=false ∧
    (ReturnBeforeExpense.SurplusMap.Apart.Intact.pairs colliding).map
      (fun p => (p.1.key,p.2.id))=[(1050,50)] ∧
    screen colliding apart=false ∧ amounts (combining colliding [note29])=[] ∧
    (match (reportOf orderFile).raw with | .ok _ => true | _ => false)=false ∧
    (reportOf pureCase).direct.length=1 ∧
    amounts pureCase=[(mainBalance,[due20,(22,60,.due 2 1 60 60)])] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.GiftLedger.Separated.Tests
