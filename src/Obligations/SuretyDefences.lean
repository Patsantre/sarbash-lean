import Obligations.ReciprocalPerformance



namespace Obligations.Surety
variable {Id Party : Type}

inductive DebtorPosition where
  | silent | admittedDebt | waivedObjections
  deriving DecidableEq

inductive Limitation where
  | notExpired | expiredWithoutPlea | expiryPleadedBySurety
  deriving DecidableEq




structure Counterclaim (Id Party : Type) where
  id : Id
  debtor : Party
  creditor : Party
  balance : Nat
  passivePerformableFrom : Nat
  homogeneous : Bool := true
  legallyAvailable : Bool := true

def Counterclaim.available [DecidableEq Id] [DecidableEq Party] (c : Counterclaim Id Party)
    (secured : Id) (debtor creditor : Party) (day : Nat) : Nat :=
  if c.id != secured && c.debtor = creditor && c.creditor = debtor &&
      c.homogeneous && c.legallyAvailable && c.passivePerformableFrom ≤ day
  then c.balance else 0

inductive DirectRecovery (Id Party : Type) where

  | originalAssessment


  | itemized (counter : Counterclaim Id Party) (otherCollection : Nat)

structure Pleas (Id Party : Type) where
  secured : Id
  underlyingLimitation : Limitation := .notExpired
  personalLimitation : Limitation := .notExpired


  suspendedPrice : Nat := 0
  direct : DirectRecovery Id Party := .originalAssessment
  invokesSetoff : Bool := false

structure Hearing (Id Party : Type) extends Pleas Id Party where
  debtorPosition : DebtorPosition := .silent
  contractualBan : Bool := false

def Hearing.banIsVoid (h : Hearing Id Party) : Bool := h.contractualBan

def Pleas.barsSuit (h : Pleas Id Party) : Bool :=
  h.underlyingLimitation = .expiryPleadedBySurety || h.personalLimitation = .expiryPleadedBySurety



def Pleas.recoverable [DecidableEq Id] [DecidableEq Party] (h : Pleas Id Party)
    (debtor creditor : Party) (day : Nat) (subsidiary : Bool) (priorDirect amount : Nat) (credited : Id → Nat) : Nat :=
  match h.direct with
  | .originalAssessment => if subsidiary then amount - priorDirect else amount
  | .itemized c other =>
    let possible := c.available h.secured debtor creditor day - credited c.id
    if subsidiary then amount - (possible + other)
    else if h.invokesSetoff then amount - possible else amount

end Obligations.Surety
