import Dogma.Domain



set_option autoImplicit false
namespace Dogma.Faith

inductive Stage where | forming | performing | varying | windingUp
  deriving Repr, DecidableEq

inductive Reach where | hypothesis | enumeration | author
  deriving Repr, DecidableEq

inductive Sphere where | obligation | otherCivil | outside
  deriving Repr, DecidableEq

structure Reading where
  stages : Reach
  analogous : Bool
  trapRequired : Bool
  deriving Repr, DecidableEq




def applies (v : Reach) (s : Stage) : Bool :=
  match v with
  | .hypothesis => s == .performing || s == .varying
  | .enumeration => s != .varying
  | .author => true

def Covered (v : Reach) (s : Stage) : Prop :=
  match s with
  | .forming | .windingUp => v = .enumeration ∨ v = .author
  | .performing => True
  | .varying => v = .hypothesis ∨ v = .author

theorem applies_iff (v : Reach) (s : Stage) :
    applies v s = true ↔ Covered v s := by
  cases v <;> cases s <;> simp [applies,Covered]

structure Participation where
  deal : Deal
  left : Person
  right : Person
  field : Sphere
  deriving Repr, DecidableEq

inductive Standard where | general | regard | assist | inform
  deriving Repr, DecidableEq

def reciprocal (c : Participation) (who other : Person) : Bool :=
  c.left != c.right &&
   ((who == c.left && other == c.right) || (who == c.right && other == c.left))

def general (c : Participation) (who other : Person) :=
  c.field != .outside && reciprocal c who other

def duty (c : Participation) (r : Reading) (s : Stage)
    (who other : Person) (a : Standard) :=
  general c who other &&
  (a == .general || ((c.field == .obligation || r.analogous) && applies r.stages s))

def Counterparts (c : Participation) (x y : Person) : Prop :=
  c.left ≠ c.right ∧ ((x = c.left ∧ y = c.right) ∨ (x = c.right ∧ y = c.left))

theorem duty_iff (c : Participation) (r : Reading) (s : Stage)
    (x y : Person) (a : Standard) :
    duty c r s x y a = true ↔ c.field ≠ .outside ∧ Counterparts c x y ∧
    (a = .general ∨ ((c.field = .obligation ∨ r.analogous = true) ∧ Covered r.stages s)) := by
  simp [duty,general,reciprocal,Counterparts,applies_iff,and_assoc]

theorem in_both_directions (c : Participation) (r : Reading) (s : Stage)
    (x y : Person) (a : Standard) :
    duty c r s x y a = duty c r s y x a := by
  rw [Bool.eq_iff_iff,duty_iff,duty_iff]
  simp only [Counterparts]
  have flip : (x = c.left ∧ y = c.right ∨ x = c.right ∧ y = c.left) ↔
      (y = c.left ∧ x = c.right ∨ y = c.right ∧ x = c.left) := by
    rw [or_comm, and_comm (a:= x = c.right), and_comm (a:= x = c.left)]
  rw [flip]

def writer : Reading := ⟨.author,false,true⟩
def narrower : Reading := ⟨.hypothesis,false,true⟩
def literal : Reading := ⟨.enumeration,false,true⟩
def examplePart : Participation := ⟨7,10,20,.obligation⟩

theorem four_stages :
    duty examplePart writer .forming 10 20 .regard = true ∧
    duty examplePart narrower .forming 10 20 .regard = false ∧
    duty examplePart literal .performing 20 10 .assist = true ∧
    duty examplePart writer .varying 10 20 .assist = true ∧
    duty examplePart literal .varying 10 20 .assist = false ∧
    duty examplePart writer .windingUp 20 10 .inform = true ∧
    duty examplePart writer .windingUp 30 10 .inform = false ∧
    duty {examplePart with field := .otherCivil} writer .forming 10 20 .general = true ∧
    duty {examplePart with field := .otherCivil} writer .forming 10 20 .regard = false ∧
    duty {examplePart with field := .otherCivil} {writer with analogous := true}
      .forming 10 20 .regard = true := by decide




structure Form where
  drafter : Person
  unclear : Bool
  masksBurden : Bool
  selfServing : Bool
  deriving Repr, DecidableEq

def againstWriter (r : Reading) (f : Form) (p : Person) :=
  f.drafter == p && f.unclear && (!r.trapRequired || f.masksBurden)

def abuse (f : Form) (p : Person) :=
  f.drafter == p && f.unclear && f.masksBurden && f.selfServing

theorem interpret_iff (r : Reading) (f : Form) (p : Person) :
    againstWriter r f p = true ↔ f.drafter = p ∧ f.unclear = true ∧
      (r.trapRequired = true → f.masksBurden = true) := by
  cases h : r.trapRequired <;> simp [againstWriter,h,and_assoc]

theorem trap_iff (f : Form) (p : Person) :
    abuse f p = true ↔ f.drafter = p ∧ f.unclear = true ∧
      f.masksBurden = true ∧ f.selfServing = true := by
  simp [abuse,and_assoc]

theorem ambiguity :
    againstWriter writer ⟨10,true,false,true⟩ 10 = false ∧
    againstWriter {writer with trapRequired := false} ⟨10,true,false,true⟩ 10 = true ∧
    abuse ⟨10,true,false,true⟩ 10 = false ∧
    abuse ⟨10,true,true,true⟩ 10 = true ∧
    abuse ⟨10,true,true,false⟩ 10 = false ∧
    againstWriter writer ⟨10,true,true,true⟩ 20 = false := by decide

inductive Authority where
  | none
  | open
  | band (lower upper : Nat)
  deriving DecidableEq, Repr

def within (a : Authority) (n : Nat) : Bool :=
  match a with
  | .none => false
  | .open => true
  | .band lo hi => decide (lo ≤ n) && decide (n ≤ hi)

structure Review where
  formalPower : Bool
  adverse : Evidence
  deriving Repr, DecidableEq



def rent (r : Reading) (a : Authority) (n : Nat) (disproportion : Evidence) : Review :=
  ⟨within a n,if applies r.stages .varying then disproportion else .unknown⟩

theorem rent_iff (r : Reading) (a : Authority) (n : Nat) (risk : Evidence) (v : Review) :
    rent r a n risk = v ↔
      (v.formalPower = true ↔ a = .open ∨ ∃ lo hi, a = .band lo hi ∧ lo ≤ n ∧ n ≤ hi) ∧
      (Covered r.stages .varying → v.adverse = risk) ∧
      (¬Covered r.stages .varying → v.adverse = .unknown) := by
  cases v; cases a <;> cases h : applies r.stages .varying <;>
    simp [rent,within,← applies_iff,h,←Bool.eq_iff_iff] <;>
    simp [eq_comm,and_assoc]
  all_goals intro _; rw [Bool.eq_iff_iff]; simp



structure Assurance where
  independent : Bool
  mainReceived : Bool
  calls : Bool
  enrichmentPurpose : Bool
  deriving DecidableEq, Repr

def assurance (a : Assurance) : Option (Bool × Bool) :=
  if a.independent then some (false,a.mainReceived && a.calls && a.enrichmentPurpose)
  else none

theorem assured_iff (a : Assurance) (mainDefense bad : Bool) :
    assurance a = some (mainDefense,bad) ↔ a.independent = true ∧ mainDefense = false ∧
    (bad = true ↔ a.mainReceived = true ∧ a.calls = true ∧ a.enrichmentPurpose = true) := by
  cases a with
  | mk i m c p => cases i <;> cases m <;> cases c <;> cases p <;> cases mainDefense <;> cases bad <;> decide

theorem legality_separate :
    rent writer .open 120 .yes = ⟨true,.yes⟩ ∧
    rent writer (.band 90 110) 120 .yes = ⟨false,.yes⟩ ∧
    rent writer (.band 90 110) 110 .unknown = ⟨true,.unknown⟩ ∧
    rent literal .open 120 .yes = ⟨true,.unknown⟩ ∧
    assurance ⟨true,true,true,true⟩ = some (false,true) ∧
    assurance ⟨true,false,true,true⟩ = some (false,false) ∧
    assurance ⟨false,true,true,true⟩ = none := by decide

end Dogma.Faith
