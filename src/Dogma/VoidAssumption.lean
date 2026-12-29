import Dogma.AssumptionTests
set_option autoImplicit false
namespace Dogma.Assumption



def onlyTwo (a : Pact) (people : List Person) :=
  people.all (fun x => x == a.ref.original || x == a.ref.incoming)

def OnlyTwo (a : Pact) (people : List Person) :=
  ∀ x ∈ people, x = a.ref.original ∨ x = a.ref.incoming

theorem only_iff (a people) : onlyTwo a people=true ↔ OnlyTwo a people := by
  simp [onlyTwo,OnlyTwo,List.all_eq_true]

def debtors (a : Pact) (people : List Person) (signed t seen : Moment)
    (consent : EvidenceOfConsent) (letter : Letter) :=
  if a.signers == .debtors && onlyTwo a people && agrees .originalParties a people .other then
    some (decideOn a signed t seen consent letter)
  else none

theorem void_iff (a signed t seen e l) :
    decideOn a signed t seen e l = .void ↔
      t.through seen = true ∧ t.earlier signed = false ∧ e = .missing := by
  cases x : t.through seen <;> cases y : t.earlier signed <;> cases e <;>
    simp [decideOn,x,y,ready]
  all_goals repeat' first | split | simp | contradiction

theorem agreement_void_iff (a people signed t seen e l) :
    debtors a people signed t seen e l = some .void ↔
    a.signers = .debtors ∧ OnlyTwo a people ∧ Valid .originalParties a people ∧
    t.through seen = true ∧ t.earlier signed = false ∧ e = .missing := by
  simp [debtors,only_iff,signature,void_iff,and_assoc]

theorem no_assumption (b : Bond) (other : Person) (h : other ≠ b.debtor) :
    oweDelivery .delegate b other = [b] ∧
    ¬ ∃ x ∈ oweDelivery .delegate b other, x.debtor = other := by
  simp [oweDelivery,Ne.symm h]

open Trials
def atDay (whenSigned atTime : Nat) (consent : EvidenceOfConsent)
    (ps := [6,7]) (p := two) :=
  debtors p ps ⟨whenSigned,0⟩ ⟨atTime,0⟩ ⟨10,0⟩ consent (letter 5)

theorem cut :
    atDay 3 2 .missing = some .notSigned ∧
    atDay 3 3 .missing = some .void ∧
    atDay 3 3 .unknown = some .unknown ∧
    atDay 3 3 .missing [6] = none ∧
    atDay 3 3 .missing [1,6,7] = none ∧
    atDay 3 3 .missing [6,7,8] = none ∧
    atDay 3 3 .missing [7,6] = some .void ∧
    atDay 3 3 .missing [1,6,7] (pact .three) = none ∧
    atDay 3 3 (.now ⟨3,0⟩) = some (.changed ⟨3,0⟩) ∧
    atDay 3 3 (.inAdvance true false ⟨1,0⟩) = some .wait ∧
    atDay 3 5 (.inAdvance true false ⟨1,0⟩) = some (.changed ⟨5,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Assumption
