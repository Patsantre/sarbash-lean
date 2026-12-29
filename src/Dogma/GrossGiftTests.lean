import Dogma.GrossGiftReading
import Dogma.GiftTimingTests
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 49000
namespace Dogma.Repeat.GiftLedger.Separated.Gross.Cases
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)

open Inbox.Only.Cases (piece)
open Dogma.Repeat.GiftLedger.Separated.Tests (one surplus mixB apart lateA mainBalance other event sent doc20 doc22)
open Dogma.Repeat.GiftLedger.Separated.GiftTiming.Trials (docGift delayed twoDocs)
def cashCase (pos : Nat) (paper := 51) (v : FilingReview.Reading := .filing1239) : Input :=
  let x := {sent 22 52 7 999 with order:=pos}
  ⟨surplus 35 v mixB [sent 20 45 35,x] [doc20,docGift paper],
   [⟨x,.document 1024⟩],.reserved,.single⟩
def own60 : ReimbursementCost.Payment := ⟨1,ReimbursementCost.Tests.wire 42 60 22 2,93,none⟩
def enlarged : ReimbursementCost.Book :=
  {mixB with
   lots:=mixB.lots ++ [⟨93,⟨1,31⟩,2,2,60⟩],
   rows:=[ReimbursementCost.Tests.first,own60,GiftLedger.Tests.giftB]}
def afterFull := one (surplus 35 .receipt1238 enlarged
    [sent 20 45 35,sent 22 46 7 42] [doc20,docGift 24])
def cash := cashCase 52
def answers (i : Input) (f : GiftLedger.Facts := apart) :=
  (Gross.read i f).conditional.map fun a =>
    (a.own,a.result.items.map fun x =>
      (x.event.source,x.event.received,x.event.regained,x.event.decision))
def accepted (i : Input) := Gross.permits i apart .object

def balance20 := (20,40,35,Outcome.due 2 1 40 5)
def net (n : Nat) := [(mainBalance,[balance20,(22,n,7,Outcome.due 2 1 60 53)])]

theorem previouslyBlocked :
    GiftTiming.screen afterFull.file apart=false ∧
    GiftTiming.screen cash.file apart=false ∧
    ReturnBeforeExpense.diagnosis cash.file=.error (.history (.payment ⟨52,22,.wrongReceipt⟩)) ∧
    (Gross.read cash apart).direct=[] ∧ (Gross.read afterFull apart).direct=[] ∧
    (Gross.read cash apart).events.map Life.Event.id=[1,2,10,20,22,28,40,45,50,52] := by
  repeat' first | apply And.intro | rfl

theorem twoSources :
    received 22 enlarged.rows=120 ∧ expense enlarged 22=60 ∧
    face afterFull.file.terms (event 22 4 1 60)=60 ∧
    (routing afterFull.file apart).book.other.map ReimbursementCost.Debit.id=[50] ∧
    answers afterFull=net 60 ∧ answers cash=net 0 ∧
    answers (cashCase 49 24)=net 0 ∧ answers (cashCase 51 24)=net 0 ∧
    accepted afterFull [piece 5,other 53]=true ∧
    accepted cash [piece 5,other 53]=true ∧
    accepted cash [piece 5,other 54]=false ∧
    accepted cash [piece 5,piece 1,other 53]=false ∧
    accepted afterFull [other 53,other 53]=false := by
  repeat' first | apply And.intro | rfl

def change (i : Input) (b : ReimbursementCost.Book) := {i with file:={i.file with book:=b}}
def debit := GiftLedger.Tests.giftB.debit
def twice := {enlarged with other:=[{debit with id:=94,time:=⟨1,55⟩,amount:=1}]}
def identifyGift : Input :=
  let r := sent 22 52 7 50
  ⟨surplus 35 .filing1239 mixB [sent 20 45 35,r] [doc20,docGift 51],
   [⟨r,.document 1024⟩],.reserved,.single⟩

theorem barriers :
    answers (cashCase 52 50)=[] ∧ answers (cashCase 52 53)=[] ∧
    answers (cashCase 52 51 .receipt1238)=[] ∧
    answers {cash with mode:=.settled}=[] ∧ answers identifyGift=[] ∧
    answers afterFull {}=[] ∧ answers afterFull GiftLedger.Tests.credit=[] ∧
    answers (change afterFull {enlarged with papers:=[]})=[] ∧
    answers (change afterFull twice)=[] ∧
    answers (change cash {mixB with rows:=[ReimbursementCost.Tests.first,
      {GiftLedger.Tests.giftB with wire:={GiftLedger.Tests.giftB.wire with recipient:=3}}]})=[] ∧
    answers {cash with notes:=[]}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.GiftLedger.Separated.Gross.Cases
