import Dogma.ReceiptEvidenceTests
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 19500000
namespace Dogma.ReceiptEvidence.Tests
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases RefundDoubt RefundDoubt.Other RefundDoubt.Other.Linked
open NoticeLedger (Copy Letter facts audit)
open SecondLook.Trials (build pay debit demand packet msg askQ)
open Linked.Examples (author quoteQ freePair after17 onlyK bothFor usedK usedD justK justD)

def timing (pos : Nat) := one ⟨8,msg 18 pos⟩
def remaining (pos : Nat) (n := 17) := answerFor (regressed n) (timing pos) author



theorem lateYetKnown :
    answerFor opening (timing 19) quoteQ = some freePair ∧
    answerFor opening (timing 19) author = some onlyK ∧
    remaining 19 = none ∧ remaining 20 = none ∧
    remaining 21 = some [usedD 20 39 17,justK 25 61] ∧
    remaining 24 = some [usedD 20 39 17,justK 25 61] ∧
    remaining 25 = none ∧ remaining 26 = some after17 := by
  repeat' first | apply And.intro | rfl

theorem lastUnit :
    remaining 19 39 = none ∧ remaining 21 39 = some [usedD 20 39 39,justK 25 61] ∧
    remaining 21 40 = none ∧ remaining 26 39 = some (rest 39) := by
  repeat' first | apply And.intro | rfl

end Dogma.ReceiptEvidence.Tests
