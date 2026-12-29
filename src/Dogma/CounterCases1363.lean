import Dogma.NoticeSurplusTrials
import Dogma.EstateHistoryTests
import Dogma.OriginBalance
import Dogma.CounterCases1344
import Dogma.AlertArrangementTests
import Dogma.AlertJointTests
import Dogma.EndorsementTie
import Dogma.PaperOrder
import Dogma.PromiseKeys
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

namespace Dogma.PassBound
open Dogma.Personal


namespace Risk
open Alert Alert.Arrangement Alert.Arrangement.Source
open Alert.Arrangement.Source.Surplus
open Alert.Against (called lack)
open Alert.Arrangement.Source.Tests (priorDay later)
open Papers.Listing.Bundle.Tests (c j)
open Transfer.SuretyOutcome (joint)


theorem extraGate (cover : Transfer.SuretyOutcome.Cover) (a : Transfer.SuretyOutcome.Joint)
    (f : Alert.File) (z : Transfer.Result) (d : Alert.Defect) (w : Alert.Basis) (v : View)
    (h : OriginalReceipt.transfer cover a = some z)
    (ok : Facts cover a.birth a.previous a.complete f)
    (atPay : f.stop = a.actual.time) (bound : z.successor.units ≤ f.p.amount)
    (unique : a.actual.uid ∉ serials f) (no : Omission.Absent f) (available : Available f d) :
    canRaise cover a f w v z.successor d = some true ↔ OriginalReceipt.Fits cover a := by
  rw [silentRight _ _ _ _ _ _ _ no]
  constructor
  · rintro ⟨y,g,_,_⟩
    exact ((OriginalReceipt.old_iff ..).mp ((review_iff ..).mp g).2.1).1
  · intro fits
    have jp := (OriginalReceipt.old_iff ..).mpr ⟨fits,h⟩
    have tm := atPay.trans (OriginalReceipt.amounts h).2.1.symm
    exact ⟨attach f w v (brief cover a.previous f w v) z,
      (review_iff ..).mpr ⟨(ask_iff ..).mpr ⟨ok,rfl⟩,jp,tm,bound,unique,rfl⟩,rfl,available⟩

def capped := Trials.limited 40
def still := {Trials.underLimit 40 with letters := []}
def wire (n : Nat) := {CounterCases.Common.paid n with previous := [priorDay]}
def passed : Transfer.Result := ⟨59,called,c.terms,⟨2,1⟩⟩
def raiseOn (n : Nat) := canRaise capped (wire n) still .claim Trials.separate called lack

theorem noNoticeFacts :
    Omission.Absent still ∧ Available still lack ∧
    Facts capped (wire 41).birth (wire 41).previous (wire 41).complete still ∧
    still.stop = (wire 41).actual.time ∧ passed.successor.units ≤ still.p.amount ∧
    (wire 41).actual.uid ∉ serials still ∧
    OriginalReceipt.transfer capped (wire 41) = some passed ∧
    ¬ OriginalReceipt.Fits capped (wire 41) := by
  refine ⟨(Surplus.absent _).mpr ?_,⟨by decide,rfl⟩,(admissible ..).mp rfl,rfl,by decide,
    by decide,rfl,?_⟩
  · rw [← service]
    exact Bool.false_ne_true
  · change ¬ (41 ≤ 40)
    decide

theorem fortyVsFortyOne :
    (ask capped j.birth [priorDay] .yes still .claim Trials.separate).map
      (fun b => (b.inclusive,b.notified)) = some (⟨99,40,60⟩,false) ∧
    OriginalReceipt.transfer capped (wire 40) = some passed ∧
    OriginalReceipt.transfer capped (wire 41) = some passed ∧
    raiseOn 40 = some true ∧ raiseOn 41 = none ∧
    joint capped (wire 41) = none ∧
    (let b := OriginalReceipt.record capped (wire 41)
     oppose .objection .claim .each still lack b.payment b.claim b.paid b.reading
       b.clauses called b.cut) = none := by
  repeat' first | apply And.intro | rfl
end Risk
namespace Succession
open Transfer Transfer.Heirs Transfer.Heirs.History
open Transfer.Heirs.History.Tests (base zero forty sixty once here other limit oldCash
  last pay run askQty oldRun two both raw wrongDead noProof uncertain)
open Transfer.Heirs.Residual.Tests (first small large)
open Transfer.Heirs.Tests (x)
def debtor (key n : Nat) := {first with what := {first.what with forKey := key, units := n}}
def beforeEight := debtor 8 49
def actualEight := {limit (other 1) (some 40) with
  direct := [beforeEight], book := [(8,oldCash 5)], entries := [Single.record two (oldCash 5) 1]}
def secondBalance := Promise.Receipts.remaining two.file 1 (volume two.principal base.cut [beforeEight])
def correctOnEight := Single.process {actualEight.cover with spent := 0} secondBalance
  Single.Tests.rates actualEight.start (oldCash 5).time (oldCash 5)
def inflated := {actualEight with
  cover := {actualEight.cover with spent := 5}, entries := [Single.record two (oldCash 5) 5]}

theorem paidByDebtorOnEight :
    Promise.Receipts.matchesDebt two.file 1 base.cut [beforeEight] = true ∧
    beforeEight.time.earlier base.notice.event.happened = true ∧
    secondBalance.due = 1 ∧
    correctOnEight.map (fun x => (x.2.successor.units,x.1.excessP)) = some (1,4) ∧
    (balanceAt actualEight ⟨two.file,Single.Tests.rates⟩ ⟨0,0⟩).due = 50 ∧
    books actualEight = false ∧ askQty actualEight = none ∧
    books inflated = true ∧ askQty inflated = none ∧
    barred actualEight (target actualEight) = true := by
  repeat' first | apply And.intro | rfl
end Succession
namespace Amount
open OriginalReceipt
open OriginalReceipt.Tests (bond limited beforePay mandate excess missing paid)
open Papers.Listing.Tests (all)
open Papers.Listing.Bundle.Tests (box)

open Succession (actualEight correctOnEight beforeEight)
open Transfer.Heirs.History.Tests (last pay forty)
def subsequent := correctOnEight.bind fun q =>
  Transfer.Single.process {actualEight.cover with spent := q.2.successor.units}
    (Transfer.Heirs.History.net actualEight) actualEight.main.terms actualEight.cut last (pay 41)
def checked := Transfer.Heirs.History.move actualEight forty.shape last 7 (pay 41)

theorem twoCapitals :
    actualEight.cover.guaranty.totalPaymentLimit = some 40 ∧
    actualEight.cover.spent = 1 ∧ actualEight.direct = [beforeEight] ∧
    correctOnEight.map (fun x => (x.2.successor.key,x.2.successor.units,x.1.excessP)) =
      some (8,1,4) ∧
    (Transfer.Heirs.History.net actualEight).due = 50 ∧
    subsequent.map (fun x => (x.2.successor,x.2.held,x.1.excessP,x.2.date)) =
      some ({loan 7 39 with creditor := 2},11,2,last) ∧
    checked = none ∧
    (Transfer.Heirs.History.assess actualEight forty.shape none last 7 (pay 41)).title = none := by
  repeat' first | apply And.intro | rfl

end Amount
end Dogma.PassBound
