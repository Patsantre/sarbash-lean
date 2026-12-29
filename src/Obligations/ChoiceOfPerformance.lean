



namespace Obligations.ChoiceOfPerformance

inductive Holder where
  | debtor
  | creditor
  | thirdParty
  deriving DecidableEq

inductive Initiative where
  | choiceBy (holder : Holder)
  | creditorDemands
  | debtorPerforms
  deriving DecidableEq



def remedyForMissedChoice : Holder → Initiative
  | .debtor => .creditorDemands
  | .creditor | .thirdParty => .debtorPerforms

structure Alternative (Performance : Type) where
  available : Performance → Prop
  multiple : ∃ a b, a ≠ b ∧ available a ∧ available b
  holder : Holder := .debtor

inductive ChoiceStage (Performance : Type) where
  | awaitingChoice
  | deadlineMissed
  | fixed (selected : Performance)


def afterChoiceDeadline {P : Type} : ChoiceStage P → ChoiceStage P
  | .awaitingChoice | .deadlineMissed => .deadlineMissed
  | .fixed p => .fixed p



inductive Fixes {P : Type} (a : Alternative P) : ChoiceStage P → Initiative → ChoiceStage P → Prop where
  | inTime {p : P} (allowed : a.available p) :
      Fixes a .awaitingChoice (.choiceBy a.holder) (.fixed p)
  | afterDeadline {p : P} (allowed : a.available p) :
      Fixes a .deadlineMissed (remedyForMissedChoice a.holder) (.fixed p)

theorem timelyChoice_iff {P : Type} (a : Alternative P) (who : Holder) (p : P) :
    Fixes a .awaitingChoice (.choiceBy who) (.fixed p) ↔ who = a.holder ∧ a.available p := by
  constructor
  · intro choice
    cases choice with
    | inTime allowed => exact ⟨rfl, allowed⟩
  · rintro ⟨rfl, allowed⟩
    exact .inTime allowed



theorem fixedMeansNoFurtherChoice {P : Type} {a : Alternative P} {start result : ChoiceStage P}
    {first : Initiative} (effective : Fixes a start first result) (again : Initiative) (next : ChoiceStage P) :
    ¬ Fixes a result again next ∧ ¬ Fixes a (afterChoiceDeadline result) again next := by
  cases effective <;> constructor <;> intro repeated <;> cases repeated

theorem overdueChoice_iff {P : Type} (a : Alternative P) (initiative : Initiative) (p : P) :
    Fixes a .deadlineMissed initiative (.fixed p) ↔
      initiative = remedyForMissedChoice a.holder ∧ a.available p := by
  constructor
  · intro choice
    cases choice with
    | afterDeadline allowed => exact ⟨rfl, allowed⟩
  · rintro ⟨rfl, allowed⟩
    exact .afterDeadline allowed



theorem debtorPerformsOnOthersDelay {P : Type} (a : Alternative P) (p : P)
    (other : a.holder = .creditor ∨ a.holder = .thirdParty) (allowed : a.available p) :
    Fixes a .deadlineMissed .debtorPerforms (.fixed p) := by
  apply (overdueChoice_iff ..).mpr
  constructor
  · rcases other with h | h <;> simp [h, remedyForMissedChoice]
  · exact allowed

structure Facultative (Performance : Type) where
  main : Performance
  substitute : Performance
  distinct : main ≠ substitute



def asTwoAlternatives {P : Type} (f : Facultative P) : Alternative P where
  available p := p = f.main ∨ p = f.substitute
  multiple := ⟨f.main, f.substitute, f.distinct, Or.inl rfl, Or.inr rfl⟩

inductive FacultativeStage where
  | nothingBegunAtDeadline
  | substituteBegunByDebtor
  | properSubstituteTenderedByDebtor


def DemandUnder320_1 {P : Type} (f : Facultative P) (stage : FacultativeStage) (p : P) : Prop :=
  stage = .nothingBegunAtDeadline ∧ p = f.main



def MustAcceptAsSubstitute {P : Type} (f : Facultative P) (stage : FacultativeStage) (p : P) : Prop :=
  stage = .properSubstituteTenderedByDebtor ∧ p = f.substitute

theorem facultativeOutcomes {P : Type} (f : Facultative P) :
    DemandUnder320_1 f .nothingBegunAtDeadline f.main ∧
    ¬ DemandUnder320_1 f .substituteBegunByDebtor f.main ∧
    MustAcceptAsSubstitute f .properSubstituteTenderedByDebtor f.substitute := by
  simp [DemandUnder320_1, MustAcceptAsSubstitute]





theorem differentDemandsAfterDelay {P : Type} (f : Facultative P) :
    Fixes (asTwoAlternatives f) .deadlineMissed .creditorDemands (.fixed f.substitute) ∧
    ¬ DemandUnder320_1 f .nothingBegunAtDeadline f.substitute := by
  constructor
  · exact Fixes.afterDeadline (a := asTwoAlternatives f) (Or.inr rfl)
  · exact fun demand => f.distinct demand.2.symm

end Obligations.ChoiceOfPerformance
