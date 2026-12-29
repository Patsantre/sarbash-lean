import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Instalments.Whole

inductive Reading where | preserveBoth | loseBoth
  deriving DecidableEq, Repr
inductive Term where | silent | concurrent | several
  deriving DecidableEq, Repr

structure Facts where
  intact : Bool
  functional : Bool
  setOfSale : Bool
  term : Term
  statute : Bool := false
  deriving DecidableEq, Repr

inductive Ground where | structureLost | functionLost | setRule | agreement | statute
  deriving DecidableEq, Repr

def physical (r : Reading) (a : Facts) :=
  match r with
  | .preserveBoth => a.intact && a.functional
  | .loseBoth => a.intact || a.functional

def Excepted (r : Reading) (a : Facts) : Prop :=
  match r with
  | .preserveBoth => a.intact = false ∨ a.functional = false
  | .loseBoth => a.intact = false ∧ a.functional = false

theorem physical_iff (r a) : physical r a = false ↔ Excepted r a := by
  cases r <;> simp [physical,Excepted] <;> cases a.intact <;> simp

def lawForSet (a : Facts) := a.setOfSale && a.term != .several
def together (a : Facts) := lawForSet a || a.term == .concurrent || a.statute

def reasons (a : Facts) : List Ground :=
  (if !a.intact then [.structureLost] else []) ++
  (if !a.functional then [.functionLost] else []) ++
  (if lawForSet a then [.setRule] else []) ++
  (if a.term == .concurrent then [.agreement] else []) ++
  (if a.statute then [.statute] else [])

def Evidence (a : Facts) : Ground → Prop
  | .structureLost => a.intact = false
  | .functionLost => a.functional = false
  | .setRule => a.setOfSale = true ∧ a.term ≠ .several
  | .agreement => a.term = .concurrent
  | .statute => a.statute = true

theorem reasons_iff (a g) : g ∈ reasons a ↔ Evidence a g := by
  have cond (b : Bool) (q : Ground) :
      g ∈ (if b then [q] else []) ↔ b = true ∧ g = q := by cases b <;> simp
  simp only [reasons,Joint.append,cond]
  cases g <;> simp [Evidence,lawForSet]

def applyTo (r : Reading) (a : Facts) (c : Case) :=
  {c with separable := physical r a, together := together a}

theorem whole_iff (r a c) :
    (applyTo r a c).together = true ↔
      Ground.setRule ∈ reasons a ∨ Ground.agreement ∈ reasons a ∨ Ground.statute ∈ reasons a := by
  simp [applyTo,together,lawForSet,reasons_iff,Evidence,or_assoc]

theorem first_question (r a c x v) :
    decidePart v (applyTo r a c) x = .losesFunction ↔
      Qualifies c.debt x ∧ x.what.units < c.debt.units ∧ Excepted r a := by
  rw [←physical_iff]
  have h (d : Case) : decidePart v d x = .losesFunction ↔
      partialOffer d x = true ∧ d.separable = false := by
    unfold decidePart
    cases partialOffer d x <;> cases d.separable <;> cases d.together <;>
      cases permits d x <;> cases (v == Threshold.strengthen && !d.inconvenience) <;> simp
  rw [h]
  simp [partialOffer,direct_iff,applyTo,and_assoc]

theorem split_iff (r a c x) :
    inside (applyTo r a c) x = true ↔
    Qualifies c.debt x ∧ x.what.units < c.debt.units ∧ ¬ Excepted r a ∧
    (a.setOfSale = false ∨ a.term = .several) ∧ a.term ≠ .concurrent ∧ a.statute = false := by
  rw [inside_iff,←physical_iff]
  simp [Divisible,applyTo,together,lawForSet,and_assoc]
  <;> cases a.setOfSale <;> simp

end Dogma.Instalments.Whole
