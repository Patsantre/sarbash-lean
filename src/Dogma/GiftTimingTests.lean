import Dogma.GiftTimingRights
import Dogma.SeparatedGiftTests

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 44000
namespace Dogma.Repeat.GiftLedger.Separated.GiftTiming
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense own debitOf countBy)
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)
open ReimbursementCost (role comparison)

namespace Trials
open Inbox.Only.Cases (piece)
open Inbox.Bases.SecondLook.Trials (demand)
open Dogma.Repeat.GiftLedger.Separated.Tests (one combining combined same35 surplus apart lateA lateB amounts due20 due22
  ownB mixB paperSplit pairing orderFile mainBalance other event sent doc20 doc22 bothDirect pureCase)

def docGift (t : Nat) := {doc22 with filing:={doc22.filing with order:=t}}
def delayed (t : Nat) (v := FilingReview.Reading.receipt1238) (s := 35) :=
  one (surplus s v mixB [lateA] [doc20,docGift t])
def twoDocs (t : Nat) (clock := 60) :=
  let x := sent 20 clock 35
  combining (surplus 35 .filing1239 mixB [x] [demand 17 20 23,demand 23 20 25,docGift t])
    (if clock < 40 then [⟨x,.document 1025⟩] else [])


def answers (i : Input) (f : GiftLedger.Facts := apart) :=
  (GiftTiming.read i f).conditional.map fun y =>
    (y.own,y.result.items.map fun e => (e.event.source,e.event.received,e.event.decision))
def can (i : Input) := GiftTiming.permits i apart .object
def real (n : Nat) := one (surplus 35 .receipt1238 ownB [lateA] [doc20,docGift n])
def wrong (n : Nat) := one (surplus 35 .receipt1238 mixB [lateA] [doc20,demand n 22 51])

theorem clockReceipt :
    amounts (delayed 51)=[] ∧
    extra (delayed 51).file apart=true ∧
    answers (delayed 49)=[(mainBalance,[due20,(22,0,.pending)])] ∧
    answers (delayed 50)=[] ∧
    answers (delayed 51)=answers (delayed 49) ∧
    (GiftTiming.read (delayed 51) apart).direct=[] ∧
    (GiftTiming.read (delayed 51) apart).events.map Life.Event.id=[1,2,10,20,22,28,40,50,60] := by
  repeat' first | apply And.intro | rfl

theorem clockFiling :
    amounts (twoDocs 51)=[] ∧
    answers (twoDocs 49)=[(mainBalance,[due20,due22])] ∧
    answers (twoDocs 50)=[] ∧
    answers (twoDocs 51)=answers (twoDocs 49) ∧
    answers (twoDocs 51 29)=answers (twoDocs 51) ∧
    can (twoDocs 51) [piece 2,piece 3,other 60]=true ∧
    can (twoDocs 51) [piece 2,piece 4]=false ∧
    can (twoDocs 51) [piece 5,other 61]=false ∧
    can (delayed 51) [piece 5]=true ∧
    can (delayed 51) [other 1]=false := by
  repeat' first | apply And.intro | rfl

theorem controls :
    answers (real 51)=[] ∧ (answers (real 49)).isEmpty=false ∧
    answers (wrong 61)=[] ∧ answers (wrong 0)=[] ∧
    answers (delayed 51) GiftLedger.Tests.credit=[] ∧
    answers (one (surplus 35 .receipt1238 mixB [lateA]
      [doc20,{docGift 51 with filing:={(docGift 51).filing with against:=9}}]))=[] ∧
    answers (one (surplus 35 .receipt1238 mixB [lateA]
      [doc20,{docGift 51 with key:=doc20.key}]))=[] := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Repeat.GiftLedger.Separated.GiftTiming
