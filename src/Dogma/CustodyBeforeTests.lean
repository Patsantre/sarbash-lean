import Dogma.CustodyBeforeReport
import Dogma.CustodySharedTrials
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
namespace Tests
open Shared.Tests
def files (viaNew : Bool) (k := 6) (m := 5) (q := 4) : Input :=
  let o := {tender63 q 7 with act:=cash 3 63 m}
  if viaNew then file8 part {o with reply:=some (back 3 k)}
  else file8 {part with answer:=some (back 2 k)} o

def before (a : Timing) (i : Input) (u := Relation.earlier) (ref := cites) :=
  (PreRequest.screen a u ref .sheetFirst .untilDenial .atReceipt .own .general i).map fun y =>
    (y.2.account.left,y.2.fresh,y.2.protectedPart)

def afterPay (a : Timing) (i : Input) (g : Meeting.Step) :=
  (PreRequest.overview a .printed .earlier .sheetFirst .untilDenial .atReceipt .own .general
    note cites i g).map fun y =>
    let b := y.2.2.2
    (Custody.retainedNumber y.1,y.2.1.2.account.left,y.2.2.1.lo,y.2.2.1.hi,
      b.1.left,b.1.confirm,b.2.2.2)

theorem different :
    Shared.Tests.now (files false) = none ∧ Shared.Tests.now (files true) = right63 ∧
    before .forecast (files false) = right63 ∧ before .forecast (files true) = right63 ∧
    before .fromOffer (files false) = none ∧ before .fromOffer (files true) = none ∧
    before .fromOffer (files false 6 4) = right63 ∧ before .fromOffer (files true 6 4) = right63 ∧
    before .forecast (files false) .earlier [] = none ∧
    before .forecast (files true) .earlier [(4,6)] = none ∧
    before .forecast (files true 6 5 0) = none := by
  repeat' first | apply And.intro | rfl

theorem close :
    before .forecast (files false 4) .earlier = none ∧
    before .forecast (files false 4) .referenceFirst = right63 ∧
    before .forecast (files true 4) .referenceFirst = none ∧
    before .forecast (files false 3) .referenceFirst = none ∧
    before .forecast (files true 5) = right63 ∧ before .forecast (files false 5) = right63 ∧
    before .forecast (files true 6 5 3) = right63 ∧
    before .forecast (files false 6 5 3) = right63 := by
  repeat' first | apply And.intro | rfl

def forged := {tender63 4 7 with
  act:=cash 3 63 5
  papers:={docs 3 4 with request:=some {ask 3 4 with sender:=11}}}
theorem changedSender :
    before .forecast (file8 part {forged with reply:=some (back 3 6)}) = none ∧
    before .forecast (file8 {part with answer:=some (back 2 6)} forged) = none := by
  exact ⟨rfl,rfl⟩

theorem report :
    afterPay .forecast (files false) (pay 4) = Shared.Tests.outstanding none ∧
    afterPay .forecast (files true) (pay 4) = Shared.Tests.outstanding (some 6) ∧
    afterPay .forecast (files true) (pay 4 (some (slip 3 10 63))) = settled (some 6) ∧
    afterPay .forecast (files false) (pay 4 (some (slip 3 10 63))) = settled none ∧
    afterPay .forecast (files true) (pay 4 (some (back 3 10))) = none ∧
    afterPay .forecast (files false) (pay 4 (some (back 3 10))) = none ∧
    afterPay .fromOffer (files true) (pay 4) = none ∧
    afterPay .fromOffer (files false) (pay 4) = none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared.PreRequest
