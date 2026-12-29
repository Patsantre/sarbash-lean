import Obligations.Money





namespace Obligations.UnilateralExercise

inductive StatutoryRight where
  | none
  | mandatory
  | dispositive
  deriving DecidableEq

inductive Origin where
  | mandatoryLaw
  | dispositiveLaw
  | contract
  deriving DecidableEq




structure Grant where
  direct : StatutoryRight := .none
  clause : Bool := false
  speciallyPermittedClause : Bool := false
  clauseOtherwiseValid : Bool := true
  noticeDays : Nat := 0
  agreedFee : Nat := 0


inductive BusinessRelation where
  | both
  | actorOnly
  | addresseeOnly
  deriving DecidableEq

structure Agreement (Party Act : Type) where
  reference : String
  actor : Party
  addressee : Party
  business : BusinessRelation
  grant : Act → Grant

variable {Party Act : Type} (a : Agreement Party Act)




def Agreement.origin (act : Act) : Option Origin :=
  let g := a.grant act
  match g.direct with
  | .mandatory => some .mandatoryLaw
  | .dispositive => some .dispositiveLaw
  | .none =>
    if g.clause && g.clauseOtherwiseValid && (a.business != .actorOnly || g.speciallyPermittedClause)
    then some .contract else none

theorem contractualRight (act : Act) (noDirect : (a.grant act).direct = .none) :
    a.origin act = some .contract ↔
      (a.grant act).clause = true ∧ (a.grant act).clauseOtherwiseValid = true ∧
        (a.business ≠ .actorOnly ∨ (a.grant act).speciallyPermittedClause = true) := by
  cases h : a.business <;> simp [Agreement.origin, noDirect, h, and_assoc]

inductive Delivery where
  | undelivered
  | received (day : Nat)
  | deemedDelivered (day : Nat)
  deriving DecidableEq

def Delivery.day : Delivery → Option Nat
  | .undelivered => none
  | .received day | .deemedDelivered day => some day



structure Notice {Party Act : Type} (agreement : Agreement Party Act) where
  act : Act
  delivery : Delivery
  exerciseOtherwiseProper : Bool := true
  causedByOtherBreach : Bool := false

def Agreement.effectiveDay (n : Notice a) : Option Nat := do
  let _ ← a.origin n.act
  let day ← n.delivery.day
  if n.exerciseOtherwiseProper then some (day + (a.grant n.act).noticeDays) else none

def Agreement.inEffect (n : Notice a) (asOf : Nat) : Bool :=
  match a.effectiveDay n with
  | none => false
  | some day => decide (day ≤ asOf)

theorem effectiveFromDelivery (n : Notice a) (received asOf : Nat)
    (right : a.origin n.act = some origin) (delivery : n.delivery.day = some received)
    (proper : n.exerciseOtherwiseProper = true) :
    a.inEffect n asOf = true ↔ received + (a.grant n.act).noticeDays ≤ asOf := by
  simp [Agreement.inEffect, Agreement.effectiveDay, right, delivery, proper]

theorem noRightNoEffect (n : Notice a) (asOf : Nat) (absent : a.origin n.act = none) :
    a.inEffect n asOf = false := by simp [Agreement.inEffect, Agreement.effectiveDay, absent]

theorem undeliveredNoEffect (n : Notice a) (asOf : Nat) (absent : n.delivery = .undelivered) :
    a.inEffect n asOf = false := by
  cases h : a.origin n.act <;> simp [Agreement.inEffect, Agreement.effectiveDay, absent, Delivery.day, h]




def Agreement.feeIncurred (n : Notice a) (asOf : Nat) : Nat :=
  if a.inEffect n asOf && a.business == .both &&
      !n.causedByOtherBreach && a.origin n.act != some .mandatoryLaw
  then (a.grant n.act).agreedFee else 0

def Agreement.feeDuty (n : Notice a) (asOf : Nat) (pay : Nat → Payment) :=
  Money.paymentDuty a.actor a.addressee pay (a.feeIncurred n asOf)

theorem mandatoryOrBreachNoFee (n : Notice a) (asOf : Nat)
    (excluded : a.origin n.act = some .mandatoryLaw ∨ n.causedByOtherBreach = true) :
    a.feeIncurred n asOf = 0 := by
  rcases excluded with h | h <;> simp [Agreement.feeIncurred, h]

theorem noExerciseNoFee (n : Notice a) (asOf : Nat) (inactive : a.inEffect n asOf = false) :
    a.feeIncurred n asOf = 0 := by simp [Agreement.feeIncurred, inactive]




structure FeeDispute where
  obviousDisproportion : Prop
  knowinglyUnfairDemand : Prop

inductive FeeDecision (d : FeeDispute) (incurred : Nat) where
  | allowFull
  | allowLess (recoverable : Nat) (lower : recoverable < incurred)
      (disproportion : d.obviousDisproportion) (unfair : d.knowinglyUnfairDemand)

def FeeDecision.amount {d : FeeDispute} {incurred : Nat} : FeeDecision d incurred → Nat
  | .allowFull => incurred
  | .allowLess amount .. => amount

theorem lowerFeeNeedsBoth (d : FeeDispute) (n : Notice a) (day : Nat)
    (decision : FeeDecision d (a.feeIncurred n day))
    (less : decision.amount < a.feeIncurred n day) :
    d.obviousDisproportion ∧ d.knowinglyUnfairDemand := by
  cases decision with
  | allowFull => exact (Nat.lt_irrefl _ less).elim
  | allowLess _ _ disproportion unfair => exact ⟨disproportion, unfair⟩




example (monthly : Nat) (positive : 0 < monthly) :
    let subscription : Agreement String Unit :=
      ⟨"Абонемент-1", "абонент", "исполнитель", .both,
        fun _ => { clause := true, agreedFee := monthly }⟩
    let notice : Notice subscription := ⟨(), .received 30, true, false⟩
    subscription.feeDuty notice 29 id = (none : Option (Obligation String Nat)) ∧
    subscription.feeDuty notice 30 id = some ⟨"абонент", "исполнитель", .perform monthly⟩ := by
  simp [Agreement.feeDuty, Agreement.feeIncurred, Agreement.inEffect, Agreement.effectiveDay,
    Agreement.origin, Delivery.day, Money.paymentDuty, Nat.ne_of_gt positive]

end Obligations.UnilateralExercise
