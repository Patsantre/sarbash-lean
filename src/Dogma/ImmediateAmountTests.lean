import Dogma.ImmediateAmountReport
import Dogma.ImmediateInventoryTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 39000
namespace Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Check
open Life Life.Ledger Mixed Revision Integrated Common Pilot Samples

def testAt (i : Integrated.Request) (s : Packet) (q : Question) :=
  (report i s q).toOption.map fun t => t.2.map fun y => y.details.map fun x =>
    (x.event.source,x.debtor,x.creditor,x.expense,x.direct,x.event.paid,x.event.received,
     x.event.document,x.event.elected,x.event.regained,x.event.decision)

def result (p : Nat) (d : Outcome) (got := 0) (chosen := some Path.repeatRegress) :=
  some [[(4,2,1,2,0,p,p,true,chosen,got,d)]]
def atOne (r : FilingReview.Reading) (n := 1) :=
  testAt (two n) beforeDelivery (requestOf .delivery .both r)

theorem five :
    atOne .filing1239 0=result 0 (.due 2 1 2 2) ∧
    atOne .receipt1238 0=result 0 .pending ∧
    atOne .filing1239=result 1 (.due 2 1 2 2) ∧
    atOne .receipt1238=result 1 (.partialReceipt 1 2) ∧
    atOne .firstReceipt=result 1 (.due 2 1 2 2) ∧
    atOne .proportional=result 1 (.due 2 1 1 1) ∧
    atOne .fullReceipt=result 1 .pending ∧
    testAt (two 0) beforeDelivery decision=result 0 .unchosen 0 none ∧
    testAt (attempt 2 1) noPapers decision=result 2 (.due 2 1 2 1) 1 ∧
    testAt (attempt 2 2) noPapers decision=result 2 (.due 2 1 2 0) 2 ∧
    testAt (attempt 2 3) noPapers decision=none := by
  repeat' first | apply And.intro | rfl

theorem allPaid (v : FilingReview.Reading) : atOne v 2=result 2 (.due 2 1 2 2) := by
  cases v <;> rfl

theorem notJustAPaper :
    testAt (Samples.after withoutProposal .refund) lateMail decision=
      some [[(4,2,1,2,2,2,0,true,some .refund,0,.refund)]] ∧
    testAt (Samples.after withoutProposal .repeatRegress) lateMail decision=result 2 (.due 2 1 2 2) ∧
    testAt (Samples.after (two 0) .refund) lateMail decision=none ∧
    testAt (two 2) questionMark decision=some [] ∧ testAt (two 2) uncertainMail decision=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Check
