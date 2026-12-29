import Dogma.ClaimDispute
set_option autoImplicit false
namespace Dogma.Deposit.Rivals.Tests
open Trials

def pending : Record := ⟨visit,21,true,true,true,none,notary⟩

theorem roles :
    Position.visibleTo .pendingEstate (a pending).debt = none ∧
    Position.visibleTo .certain (a pending).debt = some 20 ∧
    Position.visibleTo .dispute (a pending).debt = none ∧
    Position.visibleTo .dispute (b pending).debt = none ∧
    (a pending).debt.debtor = 10 ∧ (b pending).debt.debtor = 10 ∧
    (a pending).debt.creditor = 20 ∧ (b pending).debt.creditor = 21 := by decide

theorem accessCases :
    allowed pending = true ∧
    allowed {pending with other:=20} = false ∧
    allowed {pending with other:=40} = false ∧
    allowed {pending with other:=10} = false ∧
    allowed {pending with clear:=false} = false ∧
    allowed {pending with prevents:=false} = false ∧
    allowed {pending with ready:=false} = false ∧
    allowed {pending with office:=judicial false} = false ∧
    allowed {pending with office:=judicial true} = true := by decide

def left := a pending
def right := b pending

theorem twoNames :
    (tender left).receipt = (tender right).receipt ∧
    Neutral.check left (tender left) moment .absent = .recorded 100 ∧
    Neutral.check right (tender left) moment .absent = .destination ∧
    Neutral.check right (tender right) moment .absent = .recorded 100 ∧
    Neutral.check left (tender right) moment .absent = .destination ∧
    Neutral.check left (tender left) moment .unknown = .inquire ∧
    Neutral.check right (tender right) moment .present = .conflict ∧
    Neutral.check left (tender left) ⟨5,0⟩ .absent = .incomplete := by decide

end Dogma.Deposit.Rivals.Tests
