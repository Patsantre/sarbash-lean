import Dogma.RefundLetterRule
import Dogma.DirectAfterReturnTests
set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration.Direct.Crossing.Trials
open Mercy.Notice Ledger

open Direct.Tests Checks
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def sent (u : Moment) := {outstanding with message:={outstanding.message with time:=u}}
def letterAt (t : Moment) (k := 17) := Service.notDelivered (sent t) k
def missing := letterAt ⟨8,2⟩
def owe (j : Journal) (s : Service) (v := Early.leaveOpen) := balance j endPay v s
def claim (j : Journal) (s : Service) (v := Early.leaveOpen) := ask j endPay v s
def arriving (atTime : Moment) (k := 17) :=
  Service.delivered {(sent ⟨7,4⟩) with delivery:=some atTime} k

theorem earlierMessage :
    calculate (Direct.Tests.sample 5) endPay missing=none ∧
    owe (Direct.Tests.sample 5) missing=some ⟨0,5,12,0⟩ ∧
    owe (Direct.Tests.sample 5) (letterAt ⟨8,5⟩)=some ⟨0,5,12,0⟩ ∧
    claim (Direct.Tests.sample 5) missing=none ∧
    claim (journal [hasPaid 5] true) (letterAt ⟨7,4⟩)=some 12 ∧
    owe (Direct.Tests.sample 5) .unknown=none ∧
    owe (Direct.Tests.sample 5) (.notDelivered {(sent ⟨8,2⟩) with delivery:=some ⟨8,6⟩} 17)=none ∧
    owe (Direct.Tests.sample 5) (.delivered (sent ⟨8,2⟩) 17)=none ∧
    owe (Direct.Tests.sample 5) (letterAt ⟨8,3⟩)=none ∧
    owe (Direct.Tests.sample 5) (letterAt ⟨8,4⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem disputed :
    owe (Direct.Tests.sample 5) (arriving ⟨8,2⟩)=none ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,2⟩) .applies=some ⟨17,0,0,5⟩ ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,2⟩) .noChange=some ⟨0,5,12,0⟩ ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,3⟩)=none ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,4⟩)=none ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,6⟩)=some ⟨12,5,0,0⟩ ∧
    owe (Direct.Tests.sample 5) (arriving ⟨8,6⟩ 7)=some ⟨7,5,5,0⟩ ∧
    claim (journal [hasPaid 5] true) (arriving ⟨8,6⟩ 7)=some 5 ∧
    claim (Direct.Tests.sample 5) (arriving ⟨8,6⟩ 7)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Returned.Registration.Direct.Crossing.Trials
