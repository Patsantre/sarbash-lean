import Dogma.PaperList




set_option autoImplicit false

namespace Dogma.Personal.Papers.Listing.Sources
open Transfer Exceptions
open Transfer.Collateral (Case)

inductive Acts where
  | withActs
  | statutesOnly
  deriving Repr, DecidableEq

def oldRange (r : Exceptions.Reading) := if r = .exposition then Acts.statutesOnly else Acts.withActs

def accept (a : Acts) (r : Exceptions.Reading) (i : Instrument) (q : Issue) : Source → Bool
  | .otherAct => a == .withActs
  | x => permit r i q x

def Pair (x y u v : Person) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def Applies (a : Acts) (r : Exceptions.Reading) (i : Instrument) (q : Issue) : Source → Prop
  | .statute => True
  | .otherAct => a = .withActs
  | .contract u v =>
    ((r = .literal ∨ (r = .interPartes ∧ external q = false)) ∧ Pair i.surety i.debtor u v) ∨
    ((r = .exposition ∨ (r = .interPartes ∧ external q = true)) ∧ Pair i.creditor i.surety u v)
  | .relations u v =>
    Pair i.surety i.debtor u v ∧ (r = .literal ∨ (r = .interPartes ∧ external q = false))

theorem accept_iff (a r i q x) : accept a r i q x = true ↔ Applies a r i q x := by
  cases x with
  | statute => simp [accept,permit,Applies]
  | otherAct => simp [accept,Applies]
  | contract u v => exact scope ..
  | relations u v => simp [accept,permit,pair,Pair,Applies]

theorem publicOnly (a r i q s t) :
    accept a r i q .statute = accept a s i t .statute ∧
    accept a r i q .otherAct = accept a s i t .otherAct :=
  ⟨rfl,rfl⟩

theorem privateOnly (a b r i q u v) :
    accept a r i q (.contract u v) = accept b r i q (.contract u v) ∧
    accept a r i q (.relations u v) = accept b r i q (.relations u v) :=
  ⟨rfl,rfl⟩

def inScope (a : Acts) (b : Case) (q : Issue) (x : Clause) :=
  x.target == b.payment.i.id && x.question == q && accept a b.reading b.payment.i q x.source

def active (a : Acts) (b : Case) (q : Issue) (s : Bool) :=
  b.clauses.any fun x => inScope a b q x && x.suppress == s && x.effective == .yes

def openQuestion (a : Acts) (b : Case) (q : Issue) :=
  b.clauses.any fun x => inScope a b q x && (x.effective == .unknown || x.effective == .conflict)

def retain (a : Acts) (b : Case) (q : Issue) :=
  if openQuestion a b q || (active a b q true && active a b q false) then none
  else some (!active a b q true)

def Addresses (a : Acts) (b : Case) (q : Issue) (x : Clause) :=
  x.target = b.payment.i.id ∧ x.question = q ∧ Applies a b.reading b.payment.i q x.source

def Position (a : Acts) (b : Case) (q : Issue) (s : Bool) :=
  ∃ x ∈ b.clauses, Addresses a b q x ∧ x.suppress = s ∧ x.effective = .yes

def Certain (a : Acts) (b : Case) (q : Issue) :=
  ∀ x ∈ b.clauses, Addresses a b q x → x.effective ≠ .unknown ∧ x.effective ≠ .conflict

theorem inScope_iff (a b q x) : inScope a b q x = true ↔ Addresses a b q x := by
  simp [inScope,Addresses,and_assoc,accept_iff]

theorem active_iff (a b q s) : active a b q s = true ↔ Position a b q s := by
  simp only [Position,active,List.any_eq_true,Bool.and_eq_true,inScope_iff,beq_iff_eq,and_assoc]

theorem certain_iff (a b q) : openQuestion a b q = false ↔ Certain a b q := by
  rw [← Bool.not_eq_true]
  simp [openQuestion,List.any_eq_true,inScope_iff,Certain,not_or]

def Regular (a : Acts) (b : Case) (q : Issue) (v : Bool) :=
  Certain a b q ∧ ¬ (Position a b q true ∧ Position a b q false) ∧
  (Position a b q true ↔ v = false)

theorem retain_iff (a b q v) : retain a b q = some v ↔ Regular a b q v := by
  simp only [retain,Regular,← certain_iff,← active_iff]
  cases openQuestion a b q <;> cases active a b q true <;>
    cases active a b q false <;> cases v <;> decide

theorem oldDecision (b : Case) (q : Issue) :
    retain (oldRange b.reading) b q = Collateral.clause b q := by
  have same (x) : accept (oldRange b.reading) b.reading b.payment.i q x =
      permit b.reading b.payment.i q x := by
    cases x <;> cases b.reading <;> rfl
  simp only [retain,active,openQuestion,Collateral.clause,retains,unclear,flagged,
    applies,inScope,same]

end Dogma.Personal.Papers.Listing.Sources
