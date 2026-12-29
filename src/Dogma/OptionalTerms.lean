import Dogma.ElectionArchive




set_option autoImplicit false
namespace Dogma.Optional
open Alternative

structure Pair where
  principal : Act
  backup : Act
  authorized : Person
  deriving Repr, DecidableEq

def fits (a : Case) (z : Pair) :=
  a.suitable && a.grantTo.isNone && a.acts.length == 2 &&
  z.authorized == a.d && z.principal != z.backup &&
  decide (z.principal ∈ a.acts) && decide (z.backup ∈ a.acts)

def Structure (a : Case) (z : Pair) :=
  Admissible a ∧ a.grantTo = none ∧ a.acts.length = 2 ∧ z.authorized = a.d ∧
    z.principal ≠ z.backup ∧ z.principal ∈ a.acts ∧ z.backup ∈ a.acts

theorem fits_iff (a : Case) (z : Pair) : fits a z = true ↔ Structure a z := by
  have h : a.grantTo.isNone = true ↔ a.grantTo = none := by cases a.grantTo <;> simp
  simp [fits,Structure,h,suitable_iff,and_assoc]

inductive Reading where
  | incomplete
  | inconsistent
  | clearAlternative
  | doubt
  | hierarchy (clause : Pair)
  deriving Repr, DecidableEq

structure Text where
  terms : Case
  evaluated : Reading
  labelUsed : Bool
  deriving Repr, DecidableEq

inductive Regime where
  | ordinary
  | alternative
  | optional (p : Pair)
  | unexamined
  | inconsistent
  deriving Repr, DecidableEq

def classify (x : Text) :=
  match x.evaluated with
  | .incomplete => Regime.unexamined
  | .inconsistent => .inconsistent
  | .hierarchy z => if fits x.terms z then .optional z else .inconsistent
  | .clearAlternative | .doubt =>
    if x.terms.suitable then .alternative
    else if x.terms.acts.length == 1 && x.evaluated == Reading.doubt then .ordinary else .inconsistent

theorem optional_iff (x : Text) (z : Pair) :
    classify x = .optional z ↔ x.evaluated = .hierarchy z ∧ Structure x.terms z := by
  simp only [classify,← fits_iff]
  cases x.evaluated <;> simp <;> repeat' first | split | simp_all
  all_goals rintro rfl; assumption

theorem alternative_iff (x : Text) :
    classify x = .alternative ↔
      (x.evaluated = .clearAlternative ∨ x.evaluated = .doubt) ∧ Admissible x.terms := by
  simp only [classify,← suitable_iff]
  cases x.evaluated <;> simp <;> repeat' first | split | simp_all

theorem name (x : Text) (b : Bool) :
    classify {x with labelUsed:=b} = classify x := by rfl

def menu (t : Moment) (x : Text) (i : Act) : Option Bool :=
  match classify x with
  | .ordinary => some (decide (i ∈ x.terms.acts))
  | .optional z => some (i == z.principal)
  | .alternative => some (maySelect {} x.terms t [] x.terms.k i)
  | .unexamined | .inconsistent => none

def terms := {orderWork with acts:=[sum,work]}
def clause : Pair := ⟨sum,work,10⟩
def alternative : Text := ⟨terms,.doubt,false⟩
def optional : Text := ⟨terms,.hierarchy clause,false⟩
def onlyMoney : Text := ⟨{terms with acts:=[sum]},.doubt,false⟩
def byCode : Nat → Text
  | 0 => alternative
  | 1 => ⟨terms,.clearAlternative,true⟩
  | 2 => optional
  | _ => onlyMoney

def offerings (n : Nat) := do
  let p ← menu ⟨9,0⟩ (byCode n) sum
  let q ← menu ⟨9,0⟩ (byCode n) work
  some [p.toNat,q.toNat]

theorem presumption :
    classify optional = .optional clause ∧ classify alternative = .alternative ∧
    classify {alternative with evaluated:=.incomplete} = .unexamined ∧
    classify {optional with evaluated:=.hierarchy {clause with authorized:=20}} = .inconsistent ∧
    classify {optional with evaluated:=.hierarchy {clause with backup:=cookies 9}} = .inconsistent ∧
    classify onlyMoney = .ordinary ∧
    menu ⟨9,0⟩ {alternative with evaluated:=.incomplete} work = none ∧
    menu ⟨8,2⟩ alternative work = some false ∧
    offerings 0 = some [1,1] ∧ offerings 1 = some [1,1] ∧
    offerings 2 = some [1,0] ∧ offerings 3 = some [1,0] := by
  repeat' first | apply And.intro | rfl

end Dogma.Optional
