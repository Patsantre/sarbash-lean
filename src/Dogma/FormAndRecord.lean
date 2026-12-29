import Dogma.FutureSchedule
import Obligations.AssignmentForm
set_option autoImplicit false
namespace Dogma.Cession.Form
open Obligations.ClaimTransfer.Formality

inductive Standard where | minimum | identical
  deriving Repr, DecidableEq

inductive Origin where
  | other
  | unknown
  | deal (adopted : Level) (voluntary : Bool)
  deriving DecidableEq

def rank : Level → Nat | .oral => 0 | .written => 1 | .notarial => 2
def known : Origin → Option Level
  | .deal .written _ => some .written
  | .deal .notarial _ => some .notarial
  | _ => none

def fits (v : Standard) (from_ : Origin) (actual : Level) :=
  (known from_).map (fun a => if v = .minimum then actual.satisfies a else actual == a)

theorem voluntary (a : Level) (choice : Bool) :
    known (.deal a choice) = known (.deal a false) := by cases a <;> rfl

theorem level_iff (a b : Level) :
    a.satisfies b=true ↔ rank b ≤ rank a := by cases a <;> cases b <;> decide

theorem comply (v : Standard) (x : Origin) (actual : Level) :
    fits v x actual=some true ↔ ∃ a, known x=some a ∧ rank a ≤ rank actual ∧
      (v=.minimum ∨ a=actual) := by
  cases h : known x with
  | none => simp [fits,h]
  | some a =>
    cases v <;> simp [fits,h,level_iff]
    constructor
    · rintro rfl; exact ⟨Nat.le_refl _,rfl⟩
    · exact fun g => g.2.symm

theorem join (a b : Level) : rank (a.join b) = max (rank a) (rank b) := by
  cases a <;> cases b <;> decide

theorem separate (f : FileFacts Key Person) (actual : Level) :
    actual.satisfies f.required=true ↔
    rank (f.originalForm.getD .oral) ≤ rank actual ∧
      rank f.independentMinimum ≤ rank actual ∧ rank f.agreedForConclusion ≤ rank actual := by
  simp only [level_iff,FileFacts.required,join];omega

inductive When where | required | happened
  deriving DecidableEq, Repr

structure Registry where
  needed : Option Key
  recorded : Option Key
  exception : Publicity Key := .ordinary
  deriving DecidableEq

def registry (v : When) (r : Registry) : Option (Option Key) :=
  match r.exception with
  | .ordinary => some (if v=.required then r.needed else r.recorded)
  | .exempt => some none
  | .differentRegistry k => some (some k)
  | .specialRule => none

theorem filing_iff (v : When) (r : Registry) (k : Key) :
    registry v r=some (some k) ↔ r.exception=.differentRegistry k ∨
    r.exception=.ordinary ∧ ((v=.required ∧ r.needed=some k) ∨ (v=.happened ∧ r.recorded=some k)) := by
  cases h : r.exception <;> cases v <;> simp [registry,h]

theorem divergence (r : Registry) :
    registry .required r ≠ registry .happened r ↔ r.exception=.ordinary ∧ r.needed ≠ r.recorded := by
  cases h : r.exception <;> simp [registry,h]

def identifies (ref : Reference Key Person) (m : Move) :=
  ref.identifies m.deal m.id m.key m.old m.next

theorem linked (ref : Reference Key Person) (m : Move) :
    identifies ref m=true ↔ ref.contract=m.deal ∧ ref.deal=m.id ∧ ref.assignor=m.old ∧
    ref.assignee=m.next ∧ ∀ rights, ref.rights=some rights → m.key ∈ rights := by
  cases h : ref.rights <;> simp [identifies,Reference.identifies,h,Option.any,and_assoc,List.contains]
  rename_i ks
  intro _ _ _ _
  clear h
  induction ks with
  | nil => simp [List.elem]
  | cons a _ ih =>
    by_cases q : m.key=a <;> simp [List.elem,ih,q]
    split
    · next z => change decide (m.key=a)=true at z;exact False.elim (q (of_decide_eq_true z))
    · exact ih

def registered (m : Move) (a t : Moment) (k : Key) (e : RegistryEntry Key Person) :=
  identifies e.ref m && e.registry==k && e.kind==EntryKind.registered &&
    !(e.time.before (Archive.clock a)) && !((Archive.clock t).before e.time)

theorem registered_iff (m : Move) (a t : Moment) (k : Key) (xs : List (RegistryEntry Key Person)) :
    xs.any (registered m a t k) = true ↔ ∃ e ∈ xs, identifies e.ref m=true ∧ e.registry=k ∧
      e.kind=.registered ∧ e.time.before (Archive.clock a)=false ∧
        (Archive.clock t).before e.time=false := by
  simp [registered,List.any_eq_true,and_assoc]

theorem versions :
    fits .minimum (.deal .written true) .notarial = some true ∧
    fits .identical (.deal .written true) .notarial = some false ∧
    fits .minimum (.deal .notarial true) .written = some false ∧
    fits .minimum .other .oral = none ∧ fits .minimum .unknown .notarial = none ∧
    fits .minimum (.deal .oral false) .oral = none ∧
    registry .required ⟨some 8,none,.ordinary⟩ = some (some 8) ∧
    registry .happened ⟨some 8,none,.ordinary⟩ = some none ∧
    registry .required ⟨none,some 8,.ordinary⟩ = some none ∧
    registry .required ⟨some 8,none,.specialRule⟩ = none ∧
    registry .required ⟨some 8,some 8,.exempt⟩ = some none := by decide
end Dogma.Cession.Form
