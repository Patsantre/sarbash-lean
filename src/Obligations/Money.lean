import Obligations.Basic
import Obligations.PartialPerformance




namespace Obligations.Money
open PartialPerformance



def paymentDuty {Party Act : Type} (debtor creditor : Party) (pay : Nat → Act) (balance : Nat) :
    Option (Obligation Party Act) :=
  if balance = 0 then none else some ⟨debtor, creditor, .perform (pay balance)⟩

inductive PaymentEvent (o : Offer) where
  | proposed
  | credited (withinDebt : o.offered ≤ o.due)

def PaymentEvent.balance {o : Offer} : PaymentEvent o → Nat
  | .proposed => o.due
  | .credited _ => o.due - o.offered



def remainingClaim {Party Act : Type} (original : Obligation Party Act) (pay : Nat → Act)
    (o : Offer) (_matches : original.content = .perform (pay o.due)) (event : PaymentEvent o) :
    Option (Obligation Party Act) :=
  paymentDuty original.debtor original.creditor pay event.balance

theorem fullCreditClosesClaim {Party Act : Type} (original : Obligation Party Act) (pay : Nat → Act)
    (due : Nat) (sameAmount : original.content = .perform (pay due)) :
    remainingClaim original pay ⟨due, due⟩ sameAmount (.credited (Nat.le_refl _)) = none := by
  simp [remainingClaim, PaymentEvent.balance, paymentDuty]

end Obligations.Money
