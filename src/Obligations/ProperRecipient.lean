




namespace Obligations.ProperRecipient

inductive ShownBasis where
  | creditorInPerson
  | assertionOnly
  | simplePaperFromAgent
  | paperDirectFromCreditor
  | authorizedInContract
  | legallyEstablishedAuthority
  | authorityFromCircumstances
  | otherStatutoryExceptionWithProof
  deriving DecidableEq

inductive Procedure where
  | statutory
  | agreedChannel
  deriving DecidableEq





structure Presentation where
  basis : ShownBasis
  identityProvedOn : Option Nat
  generalProofRight : Bool := true
  procedure : Procedure := .statutory
  confirmedByCreditorOn : Option Nat := none
  notarizedPowerShownOn : Option Nat := none
  agreedConfirmationOn : Option Nat := none

def byDay (date : Option Nat) (asOf : Nat) : Bool :=
  match date with
  | some day => decide (day ≤ asOf)
  | none => false




def Presentation.awaitingAuthority (p : Presentation) (day : Nat) : Bool :=
  if p.basis != .simplePaperFromAgent then false
  else match p.procedure with
    | .statutory => !(byDay p.confirmedByCreditorOn day || byDay p.notarizedPowerShownOn day)
    | .agreedChannel => !(byDay p.agreedConfirmationOn day)



def Presentation.proofOutstanding (p : Presentation) (day : Nat) : Bool :=
  p.awaitingAuthority day ||
    (p.generalProofRight && (!byDay p.identityProvedOn day ||
      (p.basis == .assertionOnly && !(byDay p.confirmedByCreditorOn day || byDay p.notarizedPowerShownOn day))))

def Presentation.mayAskForNotarialProofUnder312_2 (p : Presentation) (day : Nat) : Bool :=
  p.procedure == .statutory && p.awaitingAuthority day




def Presentation.waitExcused (p : Presentation) (day : Nat) (requestedOn : Option Nat)
    (readyAndWithholdingOnlyForProof : Bool) : Bool :=
  readyAndWithholdingOnlyForProof && byDay requestedOn day && p.proofOutstanding day

theorem noSpecialDemandWithoutSimplePaper (p : Presentation) (day : Nat)
    (otherBasis : p.basis ≠ .simplePaperFromAgent) :
    p.mayAskForNotarialProofUnder312_2 day = false := by
  simp [Presentation.mayAskForNotarialProofUnder312_2, Presentation.awaitingAuthority, otherBasis]

theorem agreedConfirmationEndsWait (p : Presentation) (day : Nat)
    (basis : p.basis = .simplePaperFromAgent) (procedure : p.procedure = .agreedChannel)
    (answered : byDay p.agreedConfirmationOn day = true)
    (identified : byDay p.identityProvedOn day = true) :
    p.proofOutstanding day = false ∧ p.mayAskForNotarialProofUnder312_2 day = false := by
  simp [Presentation.proofOutstanding, Presentation.awaitingAuthority,
    Presentation.mayAskForNotarialProofUnder312_2, basis, procedure, answered, identified]




example :
    let p : Presentation := { basis := .authorizedInContract, identityProvedOn := some 9 }
    p.proofOutstanding 8 = true ∧ p.mayAskForNotarialProofUnder312_2 8 = false ∧
    p.proofOutstanding 9 = false := ⟨rfl, rfl, rfl⟩

inductive Knowledge where
  | knew
  | shouldHaveKnown
  | neitherKnewNorShouldHaveKnown
  deriving DecidableEq




inductive Authority where
  | authorized
  | unauthorized
  | formerPower (presented : Bool) (knowledge : Knowledge)
  deriving DecidableEq

def Authority.bindsCreditor : Authority → Bool
  | .authorized | .formerPower true .neitherKnewNorShouldHaveKnown => true
  | _ => false

theorem formerPowerBindsIff (presented : Bool) (knowledge : Knowledge) :
    (Authority.formerPower presented knowledge).bindsCreditor = true ↔
      presented = true ∧ knowledge = .neitherKnewNorShouldHaveKnown := by
  cases presented <;> cases knowledge <;> decide

end Obligations.ProperRecipient
