import Dogma.RefundLetterBirth
import Dogma.RefundLetterTests
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18000
namespace Dogma.Deposit.Returned.Registration.Direct.Crossing.Trials
open Mercy.Notice Ledger Direct.Tests Checks Birth
def data := journal [hasPaid 5] true
def packet (stamp : Moment) := Service.delivered {sent stamp with delivery:=some ⟨8,6⟩} 7
def previously (s : Service) := Former.ask data endPay .leaveOpen s

theorem boundary :
    data.f.context.visit.claim.born = ⟨2,1⟩ ∧
    previously (packet ⟨0,1⟩) = some 5 ∧ claim data (packet ⟨0,1⟩) = none ∧
    previously (letterAt ⟨0,1⟩ 7) = some 12 ∧ claim data (letterAt ⟨0,1⟩ 7) = none ∧
    claim data (packet ⟨2,0⟩) = none ∧ claim data (packet ⟨2,1⟩) = some 5 ∧
    claim data (packet ⟨2,2⟩) = some 5 ∧ claim data (letterAt ⟨2,1⟩ 7) = some 12 ∧
    claim data .noLetter = some 12 ∧ claim data .unknown = none := by
  repeat' first | apply And.intro | rfl

def tooEarly := {sent ⟨2,2⟩ with delivery:=some ⟨3,1⟩, limit:=⟨4,1⟩}
def removed := Service.delivered tooEarly 17
def emptyCase := journal [] true

theorem noDebtAtEntry :
    emptyCase.f.date = ⟨5,1⟩ ∧ aliveAtEntry emptyCase.f tooEarly true = false ∧
    Former.balance emptyCase endPay .applies removed = some ⟨17,0,0,0⟩ ∧
    owe emptyCase removed .applies = none ∧
    owe emptyCase removed .leaveOpen = none ∧
    owe emptyCase removed .noChange = some ⟨0,0,17,0⟩ ∧
    owe emptyCase (arriving ⟨8,1⟩) .applies = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Returned.Registration.Direct.Crossing.Trials
