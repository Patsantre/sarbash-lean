import Dogma.PromiseSelection
import Dogma.PromiseFormation



set_option autoImplicit false
namespace Dogma.Personal.Promise.Selection.Disagreement
open Obligations.Surety (Formation)

structure Case where
  id : Key
  surety : Person
  date : Moment
  debts : Inventory
  books : List DebtBalance
  cut : Moment

def drafting (c : Case) (d : Description) (shape : Formation) : Offer :=
  ⟨c.id,c.surety,d,c.date,shape⟩

def ready (c : Case) (d : Description) (shape : Formation) (z : Suit) :=
  c.books.any fun b => claim (drafting c d shape) c.debts b c.cut==some z

def texts (c : Case) (xs : List Description) (z : Suit) :=
  xs.all fun d => ready c d .writtenAgreement z

def certain (c : Case) (xs : List Description) (z : Suit) :=
  !xs.isEmpty && texts c xs z

def possible (c : Case) (xs : List Description) (z : Suit) :=
  xs.any fun d => ready c d .writtenAgreement z

theorem oneVersion (c d shape z) :
    ready c d shape z=true ↔
      ∃ b∈c.books, ∃ r, Determined d c.debts r ∧ contract shape=true ∧ r.bond=b.file.debt ∧
      r.due.all (fun k => b.file.born.through k && b.file.defaultAt.any (fun u => k.earlier u))=true ∧
      recover (derive (drafting c d shape) r) b c.cut=some z := by
  simp only [ready,List.any_eq_true,beq_iff_eq,entitlement]
  rfl

theorem certainty (c xs z) :
    certain c xs z=true ↔ xs≠[] ∧
      ∀ d∈xs, ∃ b∈c.books, claim (drafting c d .writtenAgreement) c.debts b c.cut=some z := by
  cases xs <;> simp [certain,List.isEmpty,texts,ready,List.all_eq_true,List.any_eq_true]

theorem possibility (c xs z) :
    possible c xs z=true ↔
      ∃ d∈xs, ∃ b∈c.books, claim (drafting c d .writtenAgreement) c.debts b c.cut=some z := by
  simp [possible,ready,List.any_eq_true]

theorem restriction (c xs ys z) (nonempty : ys≠[])
    (sub : ∀ d∈ys, d∈xs) (all : certain c xs z=true) :
    certain c ys z=true ∧ possible c ys z=true := by
  obtain ⟨_,w⟩ := (certainty ..).mp all
  constructor
  · exact (certainty ..).mpr ⟨nonempty,fun d h => w d (sub d h)⟩
  cases ys with
  | nil => contradiction
  | cons d ds => exact (possibility ..).mpr ⟨d,by simp,w d (sub d (by simp))⟩

theorem atRisk (c xs z) :
    possible c xs z=true ∧ certain c xs z=false ↔
     (∃ d∈xs, ready c d .writtenAgreement z=true) ∧
     (∃ e∈xs, ready c e .writtenAgreement z=false) := by
  change (xs.any (fun d => ready c d .writtenAgreement z)=true ∧ _ ↔ _)
  cases xs with
  | nil => simp [certain]
  | cons d ds =>
    rw [List.any_eq_true]
    apply and_congr_right
    intro _
    have fails (ys : List Description) :
        texts c ys z=false ↔ ∃ e∈ys, ready c e .writtenAgreement z=false := by
      induction ys with
      | nil => simp [texts]
      | cons e es ih =>
        change (ready c e .writtenAgreement z && texts c es z)=false ↔ _
        rw [Bool.and_eq_false_iff]
        simp [ih]
    change (true && texts c (d::ds) z)=false ↔ _
    rw [Bool.true_and,fails]

theorem oral (c d z) : ready c d .oralAgreement z=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,k,_⟩ := (oneVersion ..).mp ok
  contradiction

theorem consequences :
    form .author .oralAgreement=.void ∧ form .citation .oralAgreement=.invalid ∧
    form .author .notAgreed=.noPact := by decide
end Dogma.Personal.Promise.Selection.Disagreement
