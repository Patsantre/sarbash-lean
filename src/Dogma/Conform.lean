import Dogma.OrdinaryStandards
import Dogma.Priority



set_option autoImplicit false
namespace Dogma.Standard.Conform
variable {α : Type}
structure Demand (α : Type) where
  source : Source
  fits : α → Bool

inductive Fallback where | jointly | bySource | anyRule deriving Repr, DecidableEq
def main (xs : List (Demand α)) := xs.filter fun d => d.source.primary
def allMatch (xs : List (Demand α)) (a : α) := xs.all fun d => d.fits a
def kind (xs : List (Demand α)) (s : Source) (a : α) :=
  let ys := xs.filter fun d => d.source==s
  !ys.isEmpty && allMatch ys a

def accepts (v : Fallback) (xs : List (Demand α)) (a : α) :=
  if (main xs).isEmpty then
    match v with
    | .jointly => !xs.isEmpty && allMatch xs a
    | .bySource => kind xs .custom a || kind xs .ordinary a
    | .anyRule => xs.any fun d => d.fits a
  else allMatch (main xs) a

def AnyMain (xs : List (Demand α)) := ∃ d∈xs, d.source.primary=true
def All (xs : List (Demand α)) (a : α) := ∀ d∈xs, d.fits a=true
def ForKind (xs : List (Demand α)) (s : Source) (a : α) :=
  (∃ d∈xs, d.source=s) ∧ (∀ d∈xs, d.source=s → d.fits a=true)
def Fits (v : Fallback) (xs : List (Demand α)) (a : α) :=
  (AnyMain xs ∧ ∀ d∈xs, d.source.primary=true → d.fits a=true) ∨
  (¬AnyMain xs ∧ match v with
    | .jointly => xs≠[] ∧ All xs a
    | .bySource => ForKind xs .custom a ∨ ForKind xs .ordinary a
    | .anyRule => ∃ d∈xs, d.fits a=true)

theorem nonempty (xs : List α) : xs.isEmpty=false ↔ ∃ d, d∈xs := by
  cases xs with
  | nil => simp [List.isEmpty]
  | cons a t => exact iff_of_true rfl ⟨a,List.mem_cons_self ..⟩
theorem active (xs : List (Demand α)) : (main xs).isEmpty=false ↔ AnyMain xs := by
  simp [nonempty,main,List.mem_filter,AnyMain]
theorem kinds (xs : List (Demand α)) (s a) : kind xs s a=true ↔ ForKind xs s a := by
  simp only [kind,allMatch,Bool.and_eq_true,Bool.not_eq_true',nonempty,List.mem_filter,
    beq_iff_eq,ForKind,List.all_eq_true]
  simp
theorem exact (v) (xs : List (Demand α)) (a) : accepts v xs a=true ↔ Fits v xs a := by
  cases h : (main xs).isEmpty with
  | false =>
    have ok := (active ..).mp h
    simp [accepts,h,Fits,ok,allMatch,List.all_eq_true,main,List.mem_filter] at *
    <;> simp_all
  | true =>
    have no : ¬AnyMain xs := fun t => Bool.noConfusion (h.symm.trans ((active ..).mpr t))
    have eq : xs.isEmpty=false ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
    cases v <;> simp [accepts,h,Fits,no,kinds,allMatch,List.all_eq_true,All,eq,List.any_eq_true]


theorem obligatory (v) (xs : List (Demand α)) (a d) (m : d∈xs)
    (p : d.source.primary=true) (ok : accepts v xs a=true) : d.fits a=true := by
  rcases (exact ..).mp ok with ⟨_,h⟩|⟨h,_⟩
  · exact h d m p
  exact (h ⟨d,m,p⟩).elim

def feasible (v) (qs : List (List (Demand α))) (acts : List α) :=
  acts.filter fun a => qs.all fun q => accepts v q a
theorem together (v) (qs : List (List (Demand α))) (acts a) :
    a∈feasible v qs acts ↔ a∈acts ∧ ∀ q∈qs, Fits v q a := by
  simp [feasible,List.mem_filter,List.all_eq_true,exact]

end Dogma.Standard.Conform
